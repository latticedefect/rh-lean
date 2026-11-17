"""edge_state_control (registered: compute/receipts/2026-11-17_edge_state_control/proposal.md, commit d5065c3de;
this generator committed before its run).

The door's form of door_ground_states, both parities, on the family F_c = ((1+c)/2) zeta_K + ((1-c)/2) L(chi_-4) L(chi_5),
K = Q(sqrt -5) (Gamma_C, conductor 20): zK (c = 1), L2 (c = -1, no pole), B0.5, B3, B2. Per level and parity the 4 lowest
eigenvalues and states, and for each state its profile measures (outer, moment, flat, signs, edge).

Uses unchanged (read end to end): widen_budget's gl_nodes, legendre_vals, mangoldt; door_ground_states' load and
eig_low; dedekind_gaussian's arch_chi_mats; dh_control/common's coef_B, lambda_from_coef, CH4, CH5, CH20. The arch block
of zeta and the pole vector are copied from door_ground_states.level_par; its prime block is replaced by a comb over every
n with 2 <= n < x. The quick test intake/raw/plans_2026-11-17/real_axis_door/scratch/offline_control.py is this build at
J = 64 with the 2 lowest states.

Usage (repository root, `sage -python`):
  edge_state_control.py run <levels.jsonl> <J> <key,key,...|all> <ladder|x,x,...>     appends one row per (key, x)
  edge_state_control.py controls <levels.jsonl> <controls.json>
  edge_state_control.py analyze <levels.jsonl> <controls.json> <receipt dir>
EDGE_SMOKE=1 in the environment switches the sizes only (J = 12 for both bases, a 6-level ladder, small check levels).
"""
import sys, os, json, time, math
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
for _d in ("dh_control", "breathing_ladder", "dedekind_gaussian", "widen_budget", "door_ground_states"):
    sys.path.insert(0, os.path.join(HERE, "..", _d))
import widen_budget as wb
import dedekind_gaussian as dg
import door_ground_states as dgs
import common as dhc

SMOKE = os.environ.get("EDGE_SMOKE") == "1"
CACHE = {80: (".lake/breathing/cache80.json", ".lake/door/cache_odd80.json"),
         64: (".lake/breathing/cache64.json", ".lake/door/cache_odd64.json"),
         12: (".lake/breathing/cache12.json", ".lake/door/cache_odd12.json")}
J_MAIN, J_CHECK = (12, 12) if SMOKE else (80, 64)
DPS, NQ, NLOW, NMAX, NPROC = 70, 360, 4, 80, 12
CEXP = 0.6
LADDER = ["2", "3", "4", "5", "6", "8"] if SMOKE else \
    ["2", "3", "4", "5", "6", "8", "10", "12", "14", "16", "18", "20", "22", "24", "26", "28", "29", "30", "31", "32",
     "33", "34", "36", "38", "40", "43", "46", "49", "52", "56", "60", "65", "70"]
KEYS = ["zK", "L2", "B0.5", "B3", "B2"]
BASE, CTRL = ["zK", "L2"], ["B0.5", "B3", "B2"]
FUNCS = {"zK": (1, True), "L2": (-1, False), "B0.5": ("1/2", True), "B3": (3, True), "B2": (2, True)}
C4_LEVELS = ["4", "6"] if SMOKE else ["20", "28", "40", "60"]
C5_LEVELS = ["3", "5"] if SMOKE else ["12", "30", "46", "70"]
C1_LEVELS = ["6"] if SMOKE else ["20", "40"]
SPLIT_LEVELS = ["6"] if SMOKE else ["20", "28", "36", "46", "60"]
HL_RANGE = (4.0, 8.0) if SMOKE else (40.0, 60.0)
TOP, MID = ("8", "5") if SMOKE else ("70", "40")
ZEROS = {"B0.5": "compute/receipts/2026-10-25_dh_control/zeros_B0.5.json",
         "B3": "compute/receipts/2026-10-25_dh_control/zeros_B3.json"}
QI_LADDER = "compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl"


# ------------------------------------------------------------------ the functions
def lam_list(mp, key):
    """(Lambda_F(n), n = 0 ... NMAX; log q - log 4; pole?)."""
    if key == "Qi":                                    # C3: zeta * L(chi_-4), q = 4, pole
        L = [mp.mpf(0)] * (NMAX + 1)
        for n in range(2, NMAX + 1):
            p = wb.mangoldt(n)
            if p: L[n] = mp.log(p) * (1 + dhc.CH4[n % 4])
        return L, mp.mpf(0), True
    c, pole = FUNCS[key]
    cc = mp.mpf(1) / 2 if c == "1/2" else mp.mpf(c)
    return dhc.lambda_from_coef(lambda n: dhc.coef_B(n, cc), NMAX), mp.log(5), pole


def build(mp, data, nodes, xs, parity, lam, shift, pole, J):
    """The form's matrix F and the Gram G on the basis P_{2i+parity}(w/a), a = (1/2) log x."""
    x = mp.mpf(xs); a = mp.log(x) / 2
    K = 4 * J + 2
    # --- copied from door_ground_states.level_par: zeta's arch block
    mu0 = mp.mpf(0); nu = [mp.mpf(0)] * K
    for s, w in nodes:
        vv = s + 1; den = -mp.expm1(-2 * a * vv)
        mu0 += w * (mp.expm1(-2 * a * vv) - mp.expm1(-a * vv / 2)) / den
        k1 = w * mp.exp(-a * vv / 2) * vv / den
        Pk = wb.legendre_vals(mp, s, K - 1)
        for k in range(K): nu[k] += k1 * Pk[k]
    mu0 *= 2 * a; nu = [-2 * a * t for t in nu]
    C0 = -(mp.euler + mp.log(mp.pi) + mp.log(-mp.expm1(-4 * a)))
    # --- the comb over every n with 2 <= n < x: sum_n c_n (f0 + v_n sum_k leg_k P_k(v_n - 1)), c_n = Lambda_F(n)/sqrt n
    S0 = mp.mpf(0); Tk = [mp.mpf(0)] * K; used = 0
    for n in range(2, int(mp.floor(x)) + 1):
        if not (n < x) or lam[n] == 0: continue
        cn = lam[n] / mp.sqrt(n); vn = mp.log(n) / a
        Pn = wb.legendre_vals(mp, vn - 1, K - 1)
        S0 += cn
        for k in range(K): Tk[k] += cn * vn * Pn[k]
        used += 1
    G = mp.matrix(J, J); Ar = mp.matrix(J, J); Cb = mp.matrix(J, J)
    for i in range(J):
        for j in range(i, J):
            f0, leg = data[(i, j)]
            G[i, j] = G[j, i] = a * f0
            arch = f0 * (mu0 + C0) + mp.fsum(leg[k] * nu[k] for k in range(len(leg)))
            Ar[i, j] = Ar[j, i] = a * arch
            Cb[i, j] = Cb[j, i] = -2 * a * (f0 * S0 + mp.fsum(leg[k] * Tk[k] for k in range(len(leg))))
    A1, _ = dg.arch_chi_mats(mp, data, nodes, xs, J, G, Ar)
    F = Ar + A1 + shift * G + Cb
    if pole:
        # --- copied from door_ground_states.level_par: the pole vector, cosh (even) or sinh (odd)
        c = [mp.mpf(0)] * J
        for u, w in nodes:
            P = wb.legendre_vals(mp, u, 2 * J + 1)
            h = mp.cosh(a * u / 2) if parity == 0 else mp.sinh(a * u / 2)
            for i in range(J): c[i] += w * P[2 * i + parity] * h
        c = mp.matrix([a * t for t in c])
        F = F + (2 if parity == 0 else -2) * (c * c.T)
    return a, G, F, used


def series(v, parity):
    import numpy as np
    co = np.zeros(2 * len(v) + 1)
    for i, t in enumerate(v): co[2 * i + parity] = t
    return co


def profile(a, v, parity):
    """outer, moment, flat, signs, edge of g(u) = sum_i v_i P_{2i+parity}(u) on 4001 points u in [0, 1]."""
    import numpy as np
    from numpy.polynomial import legendre as Lg
    u = np.linspace(0.0, 1.0, 4001)
    g = Lg.legval(u, series(v, parity))
    g2 = g * g
    tot = np.trapezoid(g2, u)
    return {"outer": float(np.trapezoid(g2[u >= 0.8], u[u >= 0.8]) / tot),
            "moment": float(np.trapezoid(g2 * np.exp(2 * CEXP * a * u), u) / tot),
            "flat": float(math.expm1(2 * CEXP * a) / (2 * CEXP * a)),
            "signs": int(np.sum(np.sign(g[:-1]) * np.sign(g[1:]) < 0)),
            "edge": float(abs(g[-1]) / np.max(np.abs(g)))}


def _task(task):
    import mpmath as mp
    key, xs, J = task
    mp.mp.dps = DPS
    t0 = time.time()
    nodes = wb.gl_nodes(mp, NQ)
    lam, shift, pole = lam_list(mp, key)
    row = {"key": key, "x": xs, "J": J}
    for parity in (0, 1):
        data = dgs.load(CACHE[J][parity], mp, J)
        a, G, F, used = build(mp, data, nodes, xs, parity, lam, shift, pole, J)
        vals, vecs = dgs.eig_low(mp, F, G, NLOW)
        fv = [[float(t) for t in v] for v in vecs]
        row["even" if parity == 0 else "odd"] = {"mu": [mp.nstr(t, 50) for t in vals], "vec": fv,
                                                "prof": [profile(float(a), v, parity) for v in fv]}
        row["a"] = float(a); row["n_comb"] = used
    row["wall_s"] = round(time.time() - t0, 1)
    return row


def run_tasks(tasks, sink=None, tag=""):
    out = []; t0 = time.time()
    with get_context("spawn").Pool(min(NPROC, len(tasks))) as pool:
        for k, r in enumerate(pool.imap_unordered(_task, tasks, chunksize=1)):
            out.append(r)
            if sink: sink.write(json.dumps(r) + "\n"); sink.flush()
            if k % 10 == 0 or k == len(tasks) - 1:
                print(f"{tag} {r['key']} x={r['x']} J={r['J']}: even {float(r['even']['mu'][0]):+.4e} "
                      f"odd {float(r['odd']['mu'][0]):+.4e} ({r['wall_s']}s; {k + 1}/{len(tasks)}, {time.time() - t0:.0f}s)",
                      flush=True)
    return out


def stage_run(lpath, J, keys, xs):
    keys = KEYS if keys == "all" else keys.split(",")
    xs = LADDER if xs == "ladder" else xs.split(",")
    tasks = [(k, x, int(J)) for x in reversed(xs) for k in keys]
    with open(lpath, "a") as f:
        run_tasks(tasks, f, "run")
    print(f"run done: {len(tasks)} rows, J = {J}", flush=True)


def read_levels(path):
    rows = {}
    for line in open(path):
        r = json.loads(line)
        rows[(r["key"], float(r["x"]), r["J"])] = r
    return rows


def bottom(r):
    """(eigenvalue, parity name, index) of the lowest state over both parities."""
    me, mo = float(r["even"]["mu"][0]), float(r["odd"]["mu"][0])
    return (me, "even", 0) if me <= mo else (mo, "odd", 0)


# ------------------------------------------------------------------ zero side (float64)
def ghat_fn(a, v, parity):
    import numpy as np
    from numpy.polynomial import legendre as Lg
    xq, wq = Lg.leggauss(800)
    g = Lg.legval(xq, series(v, parity))
    w = a * xq; wt = a * wq
    return lambda z: np.sum(wt * g * np.exp(z * w))


def zero_split(a, v, parity, z):
    """The form on g as a sum over stored zeros: line pairs 2 g^(i gamma) g^(-i gamma); off-line pairs
    4 Re g^(zz) g^(-zz), zz = beta - 1/2 + i gamma. g^(-z) = +-g^(z) (even / odd)."""
    sg = 1.0 if parity == 0 else -1.0
    gh = ghat_fn(a, v, parity)
    line = sum(2 * (sg * gh(1j * t) ** 2).real for t in z["line_zeros"])
    off = [(b, t, m * 4 * (sg * gh(complex(b - 0.5, t)) ** 2).real) for b, t, m in z["offline_right_halfplane"]]
    return float(line), [(float(b), float(t), float(p)) for b, t, p in off]


# ------------------------------------------------------------------ controls
def stage_controls(lpath, out):
    import mpmath as mp
    import numpy as np
    from numpy.polynomial import legendre as Lg
    mp.mp.dps = DPS
    rows = read_levels(lpath)
    ctl = {}
    # C1: explicit formula on g = (1 - u^2)^6, even form at J_MAIN
    nodes = wb.gl_nodes(mp, NQ)
    data = dgs.load(CACHE[J_MAIN][0], mp, J_MAIN)
    xg, wg = Lg.leggauss(60)
    gv = (1 - xg ** 2) ** 6
    v = [float((4 * i + 1) / 2 * np.sum(wg * gv * Lg.legval(xg, [0] * (2 * i) + [1]))) if i <= 6 else 0.0
         for i in range(J_MAIN)]
    vm = mp.matrix([mp.mpf(t) for t in v])
    c1 = {}
    for key in ("B0.5", "B3"):
        lam, shift, pole = lam_list(mp, key)
        z = json.load(open(ZEROS[key]))
        for xs in C1_LEVELS:
            a, G, F, used = build(mp, data, nodes, xs, 0, lam, shift, pole, J_MAIN)
            geo = float((vm.T * F * vm)[0])
            line, off = zero_split(float(a), v, 0, z)
            zs = line + sum(p for _, _, p in off)
            c1[f"{key}:{xs}"] = {"form": geo, "zeros": zs, "line": line, "offline": zs - line,
                                 "rel": abs(geo - zs) / abs(geo)}
            print(f"C1 {key} x={xs}: form {geo:.12e} zeros {zs:.12e} rel {abs(geo - zs) / abs(geo):.2e}", flush=True)
    ctl["C1"] = c1; ctl["C1_max"] = max(t["rel"] for t in c1.values()); ctl["C1_pass"] = ctl["C1_max"] <= 1e-9
    # C2: coefficients of the two Euler products
    lz, _, _ = lam_list(mp, "zK"); l2, _, _ = lam_list(mp, "L2")
    worst = mp.mpf(0)
    for n in range(2, NMAX + 1):
        p = wb.mangoldt(n)
        if p:
            k = 0; m = n
            while m % p == 0: m //= p; k += 1
            ez = (1 + dhc.CH20[p % 20] ** k) * mp.log(p)
            e2 = (dhc.CH4[p % 4] ** k + dhc.CH5[p % 5] ** k) * mp.log(p)
        else:
            ez = e2 = mp.mpf(0)
        worst = max(worst, abs(lz[n] - ez), abs(l2[n] - e2))
    ctl["C2_max"] = mp.nstr(worst, 5); ctl["C2_pass"] = bool(worst <= mp.mpf(10) ** -25)
    print(f"C2 max {ctl['C2_max']}", flush=True)
    # C3: the generalised build against rung 2 of door_ground_states (J = 64)
    c3 = {}
    if not SMOKE:
        stored = {}
        for line in open(QI_LADDER):
            r = json.loads(line)
            if r["rung"] == 2 and r["x"] in ("10.000", "20.000"): stored[float(r["x"])] = r
        got = run_tasks([("Qi", "20", 64), ("Qi", "10", 64)], None, "C3")
        worst = mp.mpf(0)
        for r in got:
            s = stored[float(r["x"])]
            for sec in ("even", "odd"):
                for k in range(NLOW):
                    a_, b_ = mp.mpf(r[sec]["mu"][k]), mp.mpf(s[sec]["mu"][k])
                    rel = abs(a_ - b_) / abs(b_)
                    c3[f"{r['x']}:{sec}:{k}"] = mp.nstr(rel, 5)
                    worst = max(worst, rel)
        ctl["C3_max"] = mp.nstr(worst, 5); ctl["C3_pass"] = bool(worst <= mp.mpf(10) ** -25)
    else:
        ctl["C3_max"] = "smoke"; ctl["C3_pass"] = True
    ctl["C3"] = c3
    print(f"C3 max {ctl['C3_max']}", flush=True)
    # C4: J_CHECK against J_MAIN (nested forms)
    c4 = {}; ok = True; worst_up = mp.mpf("-1e99"); worst_outer = 0.0
    for key in KEYS:
        for xs in C4_LEVELS:
            lo, hi = rows[(key, float(xs), J_CHECK)], rows[(key, float(xs), J_MAIN)]
            d = {}
            for sec in ("even", "odd"):
                for k in range(NLOW):
                    up = mp.mpf(hi[sec]["mu"][k]) - mp.mpf(lo[sec]["mu"][k])
                    d[f"{sec}:{k}"] = mp.nstr(up, 8)
                    worst_up = max(worst_up, up)
                    if up > mp.mpf(10) ** -30: ok = False
            if key in BASE:
                _, sec, _ = bottom(hi)
                do = abs(hi[sec]["prof"][0]["outer"] - lo[sec]["prof"][0]["outer"])
                d["outer_diff"] = do; worst_outer = max(worst_outer, do)
                if do > 0.005: ok = False
            c4[f"{key}:{xs}"] = d
    ctl["C4"] = c4; ctl["C4_max_increase"] = mp.nstr(worst_up, 5); ctl["C4_max_outer_diff"] = worst_outer
    ctl["C4_pass"] = ok
    print(f"C4 largest increase {ctl['C4_max_increase']}, largest baseline outer difference {worst_outer:.2e}", flush=True)
    # C5: reverse-order rerun of B0.5
    got = run_tasks([("B0.5", x, J_MAIN) for x in reversed(C5_LEVELS)], None, "C5")
    worst = mp.mpf(0)
    for r in got:
        s = rows[("B0.5", float(r["x"]), J_MAIN)]
        for sec in ("even", "odd"):
            for k in range(NLOW):
                a_, b_ = mp.mpf(r[sec]["mu"][k]), mp.mpf(s[sec]["mu"][k])
                worst = max(worst, abs(a_ - b_) / abs(b_))
    ctl["C5_max"] = mp.nstr(worst, 5); ctl["C5_pass"] = bool(worst <= mp.mpf(10) ** -40)
    print(f"C5 max {ctl['C5_max']}", flush=True)
    ctl["all_pass"] = all(ctl[f"C{i}_pass"] for i in range(1, 6))
    json.dump(ctl, open(out, "w"), indent=1)
    print("controls:", {f"C{i}": ctl[f"C{i}_pass"] for i in range(1, 6)}, flush=True)


# ------------------------------------------------------------------ analysis
def g(v, p=4):
    return f"{v:.{p}g}"


def stage_analyze(lpath, cpath, R):
    import mpmath as mp
    mp.mp.dps = 30
    rows = read_levels(lpath)
    ctl = json.load(open(cpath))
    os.makedirs(os.path.join(R, "data"), exist_ok=True)
    lv = [float(x) for x in LADDER]
    per = {}
    for key in KEYS:
        tab = []
        for x in lv:
            r = rows[(key, x, J_MAIN)]
            mu, sec, _ = bottom(r)
            p = r[sec]["prof"][0]
            tab.append({"x": x, "a": r["a"], "bottom": mu, "parity": sec, **p,
                        "even_mu": [float(t) for t in r["even"]["mu"]], "odd_mu": [float(t) for t in r["odd"]["mu"]],
                        "even_prof": r["even"]["prof"], "odd_prof": r["odd"]["prof"], "n_comb": r["n_comb"]})
        per[key] = tab
    # x_c and the levels at which each parity's lowest eigenvalue turns negative
    def first_neg(key, f):
        for t in per[key]:
            if f(t) < 0: return t["x"]
        return None
    xc = {k: first_neg(k, lambda t: t["bottom"]) for k in KEYS}
    xpar = {k: {"even": first_neg(k, lambda t: t["even_mu"][0]), "odd": first_neg(k, lambda t: t["odd_mu"][0])}
            for k in KEYS}
    by = {k: {t["x"]: t for t in per[k]} for k in KEYS}
    top, mid = float(TOP), float(MID)
    # HB / RB
    HB = {}; RB = False
    for k in BASE:
        allpos = all(t["bottom"] > 0 for t in per[k])
        if not allpos: RB = True
        HB[k] = {"all_positive": allpos, "min_bottom": min(t["bottom"] for t in per[k]),
                 "outer_top": by[k][top]["outer"], "outer_mid": by[k][mid]["outer"],
                 "holds": allpos and by[k][top]["outer"] <= 0.05 and by[k][top]["outer"] < by[k][mid]["outer"]}
    # HE / RE
    HE = {}; RE = False
    for k in CTRL:
        if xc[k] is None:
            HE[k] = {"x_c": None, "enters": False, "note": "not reached: no ladder level with a negative bottom"}
            continue
        late = [t for t in per[k] if t["x"] >= 1.3 * xc[k] - 1e-12]
        if not late:
            HE[k] = {"x_c": xc[k], "enters": False, "note": "no ladder level at or above 1.3 x_c"}
            continue
        neg = all(t["bottom"] < 0 for t in late)
        edge = all(t["outer"] >= 0.15 and t["moment"] >= t["flat"] for t in late)
        fall = by[k][top]["bottom"] < late[0]["bottom"]
        bad = [t["x"] for t in late if t["outer"] < 0.05 and t["bottom"] < -1e-3]
        if bad: RE = True
        HE[k] = {"x_c": xc[k], "enters": True, "first_level": late[0]["x"], "levels": len(late), "all_negative": neg,
                 "all_edge": edge, "falls": fall, "min_outer": min(t["outer"] for t in late),
                 "min_moment_minus_flat": min(t["moment"] - t["flat"] for t in late),
                 "bottom_first": late[0]["bottom"], "bottom_top": by[k][top]["bottom"],
                 "refuting_levels": bad, "holds": neg and edge and fall}
    # HL / RL: for B0.5, among the 4 lowest even states with outer <= 0.05, the one of smallest |eigenvalue|
    HLrows = []; RL = False; hl_ok = True
    for t in per["B0.5"]:
        if not (HL_RANGE[0] <= t["x"] <= HL_RANGE[1]): continue
        cand = [(abs(t["even_mu"][i]), i) for i in range(NLOW) if t["even_prof"][i]["outer"] <= 0.05]
        if not cand:
            RL = True; hl_ok = False
            HLrows.append({"x": t["x"], "index": None})
            continue
        av, i = min(cand)
        HLrows.append({"x": t["x"], "index": i, "mu": t["even_mu"][i], "outer": t["even_prof"][i]["outer"],
                       "moment": t["even_prof"][i]["moment"], "signs": t["even_prof"][i]["signs"]})
        if av > 1e-5: hl_ok = False
    hl_by = {h["x"]: h for h in HLrows}
    ratio = None
    lo, hi = HL_RANGE
    if hl_by.get(lo, {}).get("index") is not None and hl_by.get(hi, {}).get("index") is not None:
        ratio = abs(hl_by[hi]["mu"]) / abs(hl_by[lo]["mu"])
        if ratio > 1e-3: hl_ok = False
    else:
        hl_ok = False
    HL = {"rows": HLrows, "ratio_top_over_first": ratio, "holds": hl_ok}
    entered = [k for k in CTRL if HE[k]["enters"]]
    he_holds = bool(entered) and all(HE[k]["holds"] for k in entered)
    hb_holds = all(HB[k]["holds"] for k in BASE)
    if not ctl["all_pass"]:
        verdict = "inconclusive"
    elif RB or RE or RL:
        verdict = "negative"
    elif hb_holds and he_holds and hl_ok:
        verdict = "positive"
    else:
        verdict = "inconclusive"
    # reported: the split by zeros
    split = {}
    for key in ("B0.5", "B3"):
        z = json.load(open(ZEROS[key]))
        for xs in SPLIT_LEVELS:
            r = rows[(key, float(xs), J_MAIN)]
            mu, sec, _ = bottom(r)
            parity = 0 if sec == "even" else 1
            line, off = zero_split(r["a"], r[sec]["vec"][0], parity, z)
            offs = sorted(off, key=lambda t: t[2])
            split[f"{key}:{xs}"] = {"bottom": mu, "parity": sec, "line": line, "offline_total": sum(p for _, _, p in off),
                                    "remainder": mu - line - sum(p for _, _, p in off),
                                    "largest_negative": offs[:3], "largest_positive": offs[-1:]}
    # reported: coefficients
    lams = {}
    for key in KEYS:
        L, _, _ = lam_list(mp, key)
        lams[key] = {"first12": [float(L[n]) for n in range(2, 14)],
                     "negative": [(n, float(L[n])) for n in range(2, 71) if L[n] < -mp.mpf(10) ** -20]}
    summ = {"verdict": verdict, "controls_pass": ctl["all_pass"], "HB": HB, "RB": RB, "HE": HE, "RE": RE, "HL": HL,
            "RL": RL, "x_c": xc, "x_parity": xpar, "split": split, "lambda": lams, "J": J_MAIN, "ladder": LADDER,
            "B2_reached": xc["B2"] is not None}
    json.dump(summ, open(os.path.join(R, "data", "analysis.json"), "w"), indent=1)
    with open(os.path.join(R, "data", "summary.jsonl"), "w") as f:
        for key in KEYS:
            for t in per[key]: f.write(json.dumps({"key": key, **t}) + "\n")
    write_results(R, per, by, summ, ctl)
    print(f"VERDICT: {verdict} (HB {hb_holds}, HE {he_holds} on {entered}, HL {hl_ok}; RB {RB}, RE {RE}, RL {RL}; "
          f"controls {ctl['all_pass']})", flush=True)


def write_results(R, per, by, summ, ctl):
    o = []
    o.append("# edge_state_control — results (2026-11-17)\n")
    o.append(f"VERDICT: {summ['verdict']}\n")
    if not summ["B2_reached"]:
        o.append("`B2` has no ladder level with a negative bottom: not reached; it does not enter HE.\n")
    o.append("Controls: " + ", ".join(f"{k} {ctl[k]}" for k in ("C1_max", "C2_max", "C3_max", "C4_max_increase",
             "C4_max_outer_diff", "C5_max")) + " (" + ", ".join(f"C{i}_pass {ctl[f'C{i}_pass']}" for i in range(1, 6))
             + ")\n")
    o.append("C1 per case: " + "; ".join(f"{k}: form {g(v['form'], 10)}, zeros {g(v['zeros'], 10)} (line {g(v['line'], 6)}, "
             f"off-line {g(v['offline'], 6)}), rel {g(v['rel'], 3)}" for k, v in ctl["C1"].items()) + "\n")
    HB, HE, HL = summ["HB"], summ["HE"], summ["HL"]
    o.append("## The registered quantities\n")
    for k in BASE:
        h = HB[k]
        o.append(f"* HB `{k}`: holds {h['holds']}: every bottom positive {h['all_positive']} (least {g(h['min_bottom'])}); "
                 f"`outer` of the bottom state {g(h['outer_mid'])} at level {MID}, {g(h['outer_top'])} at level {TOP}.")
    for k in CTRL:
        h = HE[k]
        if not h["enters"]:
            o.append(f"* HE `{k}`: does not enter ({h['note']}; `x_c` = {h['x_c']}).")
        else:
            o.append(f"* HE `{k}`: holds {h['holds']}: `x_c` = {g(h['x_c'])}; {h['levels']} ladder levels from "
                     f"{g(h['first_level'])}: all negative {h['all_negative']}, all edge states {h['all_edge']} (least "
                     f"`outer` {g(h['min_outer'])}, least `moment − flat` {g(h['min_moment_minus_flat'])}), bottom "
                     f"{g(h['bottom_first'])} at the first of them and {g(h['bottom_top'])} at level {TOP} (falls "
                     f"{h['falls']}); levels meeting RE: {h['refuting_levels']}.")
    o.append(f"* HL `B0.5`: holds {HL['holds']}: ratio of the localised state's |eigenvalue| at level "
             f"{g(HL_RANGE[1])} to level {g(HL_RANGE[0])}: {g(HL['ratio_top_over_first']) if HL['ratio_top_over_first'] is not None else 'n/a'}.")
    o.append(f"* RB {summ['RB']}, RE {summ['RE']}, RL {summ['RL']}.\n")
    o.append("HL, the localised even state of `B0.5` (among the 4 lowest even states with `outer ≤ 0.05`, the one of smallest "
             "|eigenvalue|):\n")
    o.append("| x | index among the even states | eigenvalue | outer | moment | signs |")
    o.append("|---|---|---|---|---|---|")
    for h in HL["rows"]:
        if h["index"] is None: o.append(f"| {g(h['x'])} | none | | | | |")
        else: o.append(f"| {g(h['x'])} | {h['index']} | {g(h['mu'])} | {g(h['outer'])} | {g(h['moment'])} | {h['signs']} |")
    o.append("")
    o.append("## Reported with no verdict\n")
    o.append("`x_c` (bottom over both parities) and the first ladder level at which each parity's lowest eigenvalue is negative:\n")
    o.append("| function | x_c | even | odd |")
    o.append("|---|---|---|---|")
    for k in KEYS:
        o.append(f"| {k} | {summ['x_c'][k]} | {summ['x_parity'][k]['even']} | {summ['x_parity'][k]['odd']} |")
    o.append("")
    for k in KEYS:
        o.append(f"### {k}: the bottom state and each parity's 4 lowest eigenvalues (J = {summ['J']})\n")
        o.append("| x | bottom | parity | outer | moment | flat | signs | edge | even: 4 lowest | odd: 4 lowest |")
        o.append("|---|---|---|---|---|---|---|---|---|---|")
        for t in per[k]:
            o.append(f"| {g(t['x'])} | {g(t['bottom'])} | {t['parity']} | {g(t['outer'], 3)} | {g(t['moment'])} | "
                     f"{g(t['flat'])} | {t['signs']} | {g(t['edge'], 3)} | {', '.join(g(v, 3) for v in t['even_mu'])} | "
                     f"{', '.join(g(v, 3) for v in t['odd_mu'])} |")
        o.append("")
    o.append("### The baselines' odd sector (HB's measures on the odd sector's lowest state)\n")
    o.append("| function | x | odd lowest | outer | moment | flat | signs |")
    o.append("|---|---|---|---|---|---|---|")
    for k in BASE:
        for t in per[k]:
            p = t["odd_prof"][0]
            o.append(f"| {k} | {g(t['x'])} | {g(t['odd_mu'][0])} | {g(p['outer'], 3)} | {g(p['moment'])} | {g(p['flat'])} | {p['signs']} |")
    o.append("")
    o.append("### The bottom eigenvalue split by zeros (stored zeros to height 100; float64)\n")
    o.append("| function : level | bottom | parity | line zeros | off-line pairs | remainder | most negative pairs (Re s, Im s, part) |")
    o.append("|---|---|---|---|---|---|---|")
    for k, v in summ["split"].items():
        neg = "; ".join(f"{g(b)} + {g(t, 6)}i: {g(p)}" for b, t, p in v["largest_negative"])
        o.append(f"| {k} | {g(v['bottom'])} | {v['parity']} | {g(v['line'])} | {g(v['offline_total'])} | {g(v['remainder'], 3)} | {neg} |")
    o.append("")
    o.append("### Coefficients of the formal −F′/F\n")
    for k in KEYS:
        L = summ["lambda"][k]
        o.append(f"* `{k}`: Λ_F(2 … 13) = {', '.join(g(v, 4) for v in L['first12'])}; negative for {len(L['negative'])} "
                 f"values of n ≤ 70" + (": " + ", ".join(f"{n} ({g(v, 4)})" for n, v in L["negative"]) if L["negative"] else "") + ".")
    o.append("")
    o.append("## What this does and does not say\n")
    o.append("* The verdict is the registered rule applied to the registered quantities at `J = 80`.")
    o.append("* A ladder to level 70 on a finite basis: it tests the reading of the by-hand argument at these levels; it does "
             "not prove the argument, and it says nothing about `ζ`.")
    o.append("* Negative eigenvalues on a finite basis are upper bounds for the true bottom; small positive ones are not certified.")
    o.append("* The thresholds were chosen after the quick test; see the proposal's last section for what was unseen.")
    open(os.path.join(R, "RESULTS.md"), "w").write("\n".join(o) + "\n")


if __name__ == "__main__":
    st = sys.argv[1]
    if st == "run": stage_run(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5])
    elif st == "controls": stage_controls(sys.argv[2], sys.argv[3])
    elif st == "analyze": stage_analyze(sys.argv[2], sys.argv[3], sys.argv[4])
    else: raise SystemExit(__doc__)
