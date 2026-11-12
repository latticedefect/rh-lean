"""door_ground_states (registered: compute/receipts/2026-11-12_door_ground_states/proposal.md, commit 4d5e9ed4).
The Connes-van Suijlekom door's form (pole term included) in both parity sectors, on rung 1 (zeta) and rung 2 (Q(i)):
the margin law lambda_1 ~ C (z_1 - gamma_1) on data not yet seen, and the door's H2 (gap) and H3 (even ground state).

Uses unchanged (read end to end): widen_budget's gl_nodes, legendre_vals, mangoldt and its `polys` construction (copied below
for the odd basis as `_pair_odd`); breathing_ladder's level_real body (copied below as `level_par`, with the basis index
2i + parity and the pole vector cosh (even) or sinh (odd)), cmin_all, transform_zeros (generalised to the odd basis below);
dedekind_gaussian's arch_chi_mats and chi4.

Pole term of qWeil on a real function: 2 A+ A-, A+- = int g e^{+-w/2}: +2 (c^T v)^2 on the even sector, -2 (s^T v)^2 on the odd.

Usage (repository root, `sage -python`):
  door_ground_states.py polys_odd <JMAX> <cache_odd.json>                                     exact odd autocorrelations (C7)
  door_ground_states.py run <cache_even> <cache_odd> <out.jsonl> <J> <dps> <N> <rung> <x,..>   one row per x, parallel
  door_ground_states.py analyze <out.jsonl> <conv.jsonl> <repro.jsonl> <bl2_ladder.jsonl> <zeros.json> <receipt dir>
"""
import sys, os, json, time
from fractions import Fraction
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'widen_budget'))
sys.path.insert(0, os.path.join(HERE, '..', 'dedekind_gaussian'))
sys.path.insert(0, os.path.join(HERE, '..', 'breathing_ladder'))
import widen_budget as wb
import dedekind_gaussian as dg
import breathing_ladder as bl

NPROC = 14
NLOW = 4
TAU_MAX, TAU_STEP = 40.0, 0.005
GAMMA1 = {1: 14.134725141734695, 2: 6.020948904697597}

# ---------------------------------------------------------------- odd autocorrelation cache (Sage), C7
_S = {}
def _pair_odd(task):
    jmax, i, j = task
    if not _S:
        wb._sage_init(jmax)
        _S.update(wb._S)
    U, V, T, s, P, PT = _S['U'], _S['V'], _S['T'], _S['s'], _S['P'], _S['PT']
    h = P[2 * i + 1](U) * P[2 * j + 1](U + V)
    H = h.integral(U)
    r = H.subs(U=1 - V) - H.subs(U=-1)
    F = r.univariate_polynomial()(s) if r != 0 else T(0)
    f0 = F(0)
    from sage.all import QQ
    assert f0 == (QQ(2) / (4 * i + 3) if i == j else 0)           # C7: int P_{2i+1} P_{2j+1} = delta 2/(4i+3)
    assert F(2) == 0                                              # C7: the autocorrelation vanishes at 2a
    q = (F - f0) // s
    assert q * s + f0 == F
    qc = q(s + 1)
    leg = [0] * (qc.degree() + 1) if qc != 0 else [0]
    rem = qc
    while rem != 0:
        d = rem.degree(); c = rem.leading_coefficient() / PT[d].leading_coefficient()
        leg[d] = c; rem = rem - c * PT[d]
    assert sum(c * PT[k] for k, c in enumerate(leg)) == qc
    return (i, j, str(f0), [str(c) for c in leg])

def stage_polys_odd(jmax, cache):
    tasks = [(jmax, i, j) for i in range(jmax) for j in range(i, jmax)]
    tasks.sort(key=lambda t: -(t[1] + t[2]))
    out = {}; t0 = time.time()
    with get_context('spawn').Pool(NPROC) as pool:
        for k, (i, j, f0, leg) in enumerate(pool.imap_unordered(_pair_odd, tasks, chunksize=1)):
            out[f"{i},{j}"] = [f0, leg]
            if k % 200 == 0: print(f"polys_odd {k}/{len(tasks)} {time.time() - t0:.0f}s", flush=True)
    json.dump({"jmax": jmax, "basis": "legendre_odd", "repr": "f0 + v * sum leg_k P_k(v-1)", "pairs": out},
              open(cache, "w"))
    print(f"polys_odd done: {len(out)} pairs, {time.time() - t0:.0f}s (C7 asserted on every pair)", flush=True)

# ---------------------------------------------------------------- matrices
_C = {}
def load(cache, mp, J):
    key = (cache, mp.mp.dps, J)
    if key not in _C:
        raw = json.load(open(cache))['pairs']
        _C[key] = {(i, j): (mp.mpf(Fraction(raw[f"{i},{j}"][0])), [mp.mpf(Fraction(c)) for c in raw[f"{i},{j}"][1]])
                   for i in range(J) for j in range(i, J)}
    return _C[key]

def level_par(mp, data, nodes, xs, J, parity):
    """breathing_ladder.level_real on the basis P_{2i+parity}(w/a); pole vector cosh (even) or sinh (odd)."""
    x = mp.mpf(xs); a = mp.log(x) / 2
    K = 4 * J + 2
    mu0 = mp.mpf(0); nu = [mp.mpf(0)] * K
    for s, w in nodes:
        vv = s + 1; den = -mp.expm1(-2 * a * vv)
        mu0 += w * (mp.expm1(-2 * a * vv) - mp.expm1(-a * vv / 2)) / den
        k1 = w * mp.exp(-a * vv / 2) * vv / den
        Pk = wb.legendre_vals(mp, s, K - 1)
        for k in range(K): nu[k] += k1 * Pk[k]
    mu0 *= 2 * a; nu = [-2 * a * t for t in nu]
    C0 = -(mp.euler + mp.log(mp.pi) + mp.log(-mp.expm1(-4 * a)))
    ms = [m for m in range(2, int(mp.floor(x)) + 1) if wb.mangoldt(m) and m < x]
    pv = {}
    for m in ms:
        vm = mp.log(m) / a
        pv[m] = (mp.log(wb.mangoldt(m)) / mp.sqrt(m), vm, wb.legendre_vals(mp, vm - 1, K - 1))
    G = mp.matrix(J, J); Ar = mp.matrix(J, J); Pr = {m: mp.matrix(J, J) for m in ms}
    for i in range(J):
        for j in range(i, J):
            f0, leg = data[(i, j)]
            G[i, j] = G[j, i] = a * f0
            arch = f0 * (mu0 + C0) + mp.fsum(leg[k] * nu[k] for k in range(len(leg)))
            Ar[i, j] = Ar[j, i] = a * arch
            for m in ms:
                cm, vm, Pm = pv[m]
                Fv = f0 + vm * mp.fsum(leg[k] * Pm[k] for k in range(len(leg)))
                Pr[m][i, j] = Pr[m][j, i] = -2 * a * cm * Fv
    c = [mp.mpf(0)] * J
    for u, w in nodes:
        P = wb.legendre_vals(mp, u, 2 * J + 1)
        h = mp.cosh(a * u / 2) if parity == 0 else mp.sinh(a * u / 2)
        for i in range(J): c[i] += w * P[2 * i + parity] * h
    c = mp.matrix([a * t for t in c])
    return {"a": a, "G": G, "Ar": Ar, "Pr": Pr, "c": c}

def form_M(mp, data, nodes, xs, J, L, rung):
    G, Ar, Pr = L["G"], L["Ar"], L["Pr"]
    M = Ar.copy(); two = None
    if rung == 1:
        for m, P in Pr.items(): M += P
    else:
        A1, A2 = dg.arch_chi_mats(mp, data, nodes, xs, J, G, Ar)
        scale = max(abs(A1[i, j]) for i in range(J) for j in range(J))
        two = float(max(abs(A1[i, j] - A2[i, j]) for i in range(J) for j in range(J)) / scale)
        M += A1
        for m, P in Pr.items():
            w = 1 + dg.chi4(m)
            if w: M += w * P
    return M, two

def eig_low(mp, F, G, nlow):
    """lowest nlow eigenvalues of F with respect to G and their G-normalised eigenvectors."""
    J = F.rows
    L = mp.cholesky(G); Li = mp.inverse(L)
    B = Li * F * Li.T; B = (B + B.T) / 2
    E, Q = mp.eigsy(B)
    order = sorted(range(J), key=lambda k: E[k])[:nlow]
    vals, vecs = [], []
    for k in order:
        y = mp.matrix(J, 1)
        for i in range(J): y[i] = Q[i, k]
        v = Li.T * y
        vals.append(E[k]); vecs.append([v[i] for i in range(J)])
    return vals, vecs

def ghat(a, v, parity, t):
    """sum_i v_i 2a (-1)^i j_{2i+parity}(a t) (float64): the cosine transform (even), the sine transform (odd)."""
    import numpy as np
    from scipy.special import spherical_jn
    J = len(v)
    vv = np.array(v, dtype=float) * np.array([(-1) ** i for i in range(J)], dtype=float) * 2 * a
    t = np.atleast_1d(t)
    return np.array([spherical_jn(2 * i + parity, a * t) for i in range(J)]).T @ vv

def transform_zeros(a, v, parity):
    import numpy as np
    ts = np.arange(TAU_STEP, TAU_MAX + TAU_STEP / 2, TAU_STEP)
    f = ghat(a, v, parity, ts)
    zs = []
    for k in np.nonzero(np.sign(f[:-1]) * np.sign(f[1:]) < 0)[0]:
        lo, hi, flo = ts[k], ts[k + 1], f[k]
        for _ in range(40):
            mid = (lo + hi) / 2; fm = ghat(a, v, parity, mid)[0]
            if flo * fm <= 0: hi = mid
            else: lo, flo = mid, fm
        zs.append(float((lo + hi) / 2))
    return zs

def c6_check(a, v, parity):
    """C6: Bessel formula against Gauss-Legendre quadrature of int g(w) cos/sin(tau w) dw at tau = 1, 7, 14, 21."""
    import numpy as np
    from numpy.polynomial import legendre as Lg
    xg, wg = Lg.leggauss(400)
    w = a * xg; wt = a * wg
    J = len(v)
    g = sum(v[i] * Lg.legval(xg, [0] * (2 * i + parity) + [1]) for i in range(J))
    taus = np.array([1.0, 7.0, 14.0, 21.0])
    trig = np.cos if parity == 0 else np.sin
    quad = np.array([np.sum(wt * g * trig(t * w)) for t in taus])
    bes = ghat(a, v, parity, taus)
    return float(np.max(np.abs(quad - bes)) / max(np.max(np.abs(quad)), 1e-300))

def _task(task):
    import mpmath as mp
    ce, co, xs, J, dps, N, rung = task
    mp.mp.dps = dps
    t0 = time.time()
    nodes = wb.gl_nodes(mp, N)
    row = {"rung": rung, "x": xs, "J": J, "dps": dps, "N": N}
    for parity, cache in ((0, ce), (1, co)):
        data = load(cache, mp, J)
        L = level_par(mp, data, nodes, xs, J, parity)
        M, two = form_M(mp, data, nodes, xs, J, L, rung)
        c = L["c"]
        sign = 2 if parity == 0 else -2
        F = M + sign * (c * c.T)
        vals, vecs = eig_low(mp, F, L["G"], NLOW)
        af = float(L["a"])
        fv = [[float(t) for t in v] for v in vecs]
        sec = "even" if parity == 0 else "odd"
        row[sec] = {"mu": [mp.nstr(t, 40) for t in vals], "vec": fv,
                    "zeros": [transform_zeros(af, v, parity) for v in fv], "archchi_twoways_rel": two}
        if parity == 0:
            pf, _ = bl.cmin_all(mp, M, L["G"], c, NLOW)
            row["pf_even"] = [mp.nstr(t, 40) for t in pf]
            row["a"] = af
            row["primes"] = sorted(L["Pr"].keys())
        if (rung == 1 and abs(float(xs) - 3) < 1e-9) or (rung == 2 and abs(float(xs) - 10) < 1e-9):
            row.setdefault("c6", {})[sec] = c6_check(af, fv[0], parity)
    row["wall_s"] = round(time.time() - t0, 1)
    return row

def stage_run(ce, co, out, J, dps, N, rung, xs):
    tasks = [(ce, co, x, J, dps, N, rung) for x in xs]
    t0 = time.time()
    with get_context('spawn').Pool(min(NPROC, len(tasks))) as pool, open(out, "a") as f:
        for k, r in enumerate(pool.imap_unordered(_task, tasks, chunksize=1)):
            f.write(json.dumps(r) + "\n"); f.flush()
            if k % 20 == 0:
                print(f"rung {rung} x={r['x']} J={J}: mu1 even {float(r['even']['mu'][0]):.4e} odd {float(r['odd']['mu'][0]):.4e} "
                      f"pf {float(r['pf_even'][0]):.4e} ({r['wall_s']}s; {k + 1}/{len(tasks)}, {time.time() - t0:.0f}s)", flush=True)

# ---------------------------------------------------------------- analysis
def dist(row, sec, rung):
    zs = row[sec]["zeros"][0]
    if not zs: return None
    z = min(zs, key=lambda t: abs(t - GAMMA1[rung]))
    return z - GAMMA1[rung]

def series(R, rung, sec):
    R = sorted([r for r in R if r["rung"] == rung], key=lambda r: float(r["x"]))
    pts = []
    for r in R:
        d = dist(r, sec, rung)
        mu = float(r[sec]["mu"][0])
        if d is not None and abs(d) <= 1 and abs(d) >= 1e-10:
            pts.append((float(r["x"]), mu, d))
    out = {"rung": rung, "sector": sec, "D": [p[0] for p in pts], "mu": [p[1] for p in pts], "d": [p[2] for p in pts]}
    out["C"] = [p[1] / p[2] for p in pts]
    mus = [p[1] for p in pts if p[1] > 0]
    span = (max(mus) / min(mus)) if mus else 0.0
    out["n"] = len(pts); out["mu_span"] = span
    out["qualifies"] = len(pts) >= 20 and span >= 1e3
    out["ML_a"] = all(p[2] > 0 for p in pts)
    out["ML_b"] = all(pts[k + 1][2] <= pts[k][2] * (1 + 1e-3) for k in range(len(pts) - 1)) if pts else False
    pos = [c for c in out["C"] if c > 0]
    out["C_ratio"] = (max(pos) / min(pos)) if (pos and len(pos) == len(out["C"])) else float("inf")
    out["ML_c"] = out["C_ratio"] <= 10
    out["RML"] = out["qualifies"] and ((not out["ML_a"]) or (not out["ML_b"]) or out["C_ratio"] > 100)
    out["ML"] = out["qualifies"] and out["ML_a"] and out["ML_b"] and out["ML_c"]
    return out

def door(R, rung):
    R = sorted([r for r in R if r["rung"] == rung], key=lambda r: float(r["x"]))
    rows = []
    for r in R:
        e = [float(t) for t in r["even"]["mu"]]; o = [float(t) for t in r["odd"]["mu"]]
        allm = sorted([(t, "even") for t in e] + [(t, "odd") for t in o])
        m1, s1 = allm[0]; m2 = allm[1][0]
        rows.append({"x": float(r["x"]), "mu1": m1, "mu2": m2, "ground": s1, "even1": e[0], "odd1": o[0],
                     "gap_rel": (m2 - m1) / abs(m1) if m1 != 0 else float("inf")})
    H2d = all(q["mu2"] - q["mu1"] >= 0.01 * abs(q["mu1"]) for q in rows)
    H3d = all(q["ground"] == "even" for q in rows)
    R2d = any(q["mu2"] - q["mu1"] < 1e-6 * abs(q["mu1"]) for q in rows)
    R3d = any(q["odd1"] < 0.99 * q["even1"] for q in rows)
    return {"rows": rows, "H2d": H2d, "H3d": H3d, "R2d": R2d, "R3d": R3d,
            "odd_ground_levels": [q["x"] for q in rows if q["ground"] == "odd"],
            "min_gap_rel": min(rows, key=lambda q: q["gap_rel"]) if rows else None}

def stage_analyze(out, conv, repro, bl2, zfile, rdir):
    R = [json.loads(l) for l in open(out) if l.strip()]
    C = [json.loads(l) for l in open(conv) if l.strip()]
    P = [json.loads(l) for l in open(repro) if l.strip()]
    B = [json.loads(l) for l in open(bl2) if l.strip()]
    ctl, fail = {}, []
    find = lambda S, rung, x: next((r for r in S if r["rung"] == rung and abs(float(r["x"]) - float(x)) < 1e-9), None)
    # C1
    c1, n1 = 0.0, 0
    for r in R:
        b = find(B, r["rung"], r["x"])
        if b is None: continue
        n1 += 1
        for k in range(NLOW):
            c1 = max(c1, abs(float(r["pf_even"][k]) - float(b["lam"][k])) / abs(float(b["lam"][k])))
    ctl["C1_pf_vs_bl2"] = c1; ctl["C1_levels"] = n1
    if c1 > 1e-30 or n1 == 0: fail.append(f"C1 {c1:.1e} over {n1} levels")
    # C2
    c2l, c2d = 0.0, 0.0
    for c in C:
        b = find(R, c["rung"], c["x"])
        if b is None: fail.append(f"C2 missing {c['rung']} {c['x']}"); continue
        for sec in ("even", "odd"):
            for k in range(NLOW):
                c2l = max(c2l, abs(float(c[sec]["mu"][k]) - float(b[sec]["mu"][k])) / abs(float(c[sec]["mu"][k])))
            dc, db = dist(c, sec, c["rung"]), dist(b, sec, b["rung"])
            if dc is not None and db is not None and abs(dc) >= 1e-10:
                c2d = max(c2d, abs(dc - db) / abs(dc))
    ctl["C2_mu_rel"] = c2l; ctl["C2_d_rel"] = c2d
    if c2l > 1e-2: fail.append(f"C2 eigenvalues {c2l:.1e}")
    if c2d > 2e-2: fail.append(f"C2 d {c2d:.1e}")
    # C3
    two = max([r[sec]["archchi_twoways_rel"] for r in R if r["rung"] == 2 for sec in ("even", "odd")] or [0.0])
    ctl["C3_archchi"] = two
    if two > 1e-20: fail.append(f"C3 {two:.1e}")
    # C4
    c4 = [float(r["x"]) for r in R if r["rung"] == 1 and float(r["x"]) <= 3.5 and float(r["even"]["mu"][0]) <= 0]
    ctl["C4_nonpositive_levels"] = len(c4)
    if c4: fail.append(f"C4 at {c4[:5]}")
    # C5
    c5 = []
    for r in R:
        e1, e2, p1 = float(r["even"]["mu"][0]), float(r["even"]["mu"][1]), float(r["pf_even"][0])
        tol = 1e-30 * max(abs(p1), 1e-300)
        if not (e1 <= p1 + tol and p1 <= e2 + tol): c5.append((r["rung"], r["x"]))
    ctl["C5_interlacing_failures"] = len(c5)
    if c5: fail.append(f"C5 at {c5[:5]}")
    # C6
    c6 = max([v for r in R if "c6" in r for v in r["c6"].values()] or [float("inf")])
    ctl["C6_bessel_vs_quad"] = c6
    if c6 > 1e-8: fail.append(f"C6 {c6:.1e}")
    # C8
    c8 = 0.0
    for p in P:
        b = find(R, p["rung"], p["x"])
        for sec in ("even", "odd"):
            c8 = max(c8, max(abs(float(p[sec]["mu"][k]) - float(b[sec]["mu"][k])) for k in range(NLOW)))
    ctl["C8_repro"] = c8
    if c8 > 1e-50 or not P: fail.append(f"C8 {c8:.1e}")
    S = {f"{rung}_{sec}": series(R, rung, sec) for rung in (1, 2) for sec in ("even", "odd")}
    Dd = {rung: door(R, rung) for rung in (1, 2)}
    qual = [s for s in S.values() if s["qualifies"]]
    ML = all(s["ML"] for s in qual) and S["1_odd"]["qualifies"] and S["2_odd"]["qualifies"]
    RML = any(s["RML"] for s in qual)
    vML = ("inconclusive (control failed: " + "; ".join(fail) + ")") if fail else \
        ("positive" if ML else ("negative" if RML else "inconclusive"))
    D1 = Dd[1]
    vD = ("inconclusive (control failed: " + "; ".join(fail) + ")") if fail else \
        ("positive" if (D1["H2d"] and D1["H3d"]) else ("negative" if (D1["R2d"] or D1["R3d"]) else "inconclusive"))
    verdict = f"ML {vML.split(' ')[0]}; D {vD.split(' ')[0]}" + (f" (controls failed: {'; '.join(fail)})" if fail else "")
    json.dump({"controls": ctl, "fail": fail, "verdict": verdict, "series": S,
               "door": {str(k): v for k, v in Dd.items()}}, open(os.path.join(rdir, "data", "analysis.json"), "w"),
              indent=1, default=str)
    Lines = [f"# door_ground_states — results (2026-11-12)", "", f"VERDICT: {verdict}", "",
             "Controls: " + ", ".join(f"{k} {v:.1e}" if isinstance(v, float) else f"{k} {v}" for k, v in ctl.items())
             + (" (PASS)" if not fail else " (FAIL)"), "", "## Part ML (the margin law)", "",
             "| series | levels in D | μ₁ span | qualifies | ML-a (d > 0) | ML-b (d not increasing) | max C / min C | C range |",
             "|---|---|---|---|---|---|---|---|"]
    for k, s in S.items():
        cr = f"{min(s['C']):.3g} … {max(s['C']):.3g}" if s["C"] else "—"
        Lines.append(f"| rung {s['rung']} {s['sector']} | {s['n']} | {s['mu_span']:.3g} | {s['qualifies']} | {s['ML_a']} | "
                     f"{s['ML_b']} | {s['C_ratio']:.3g} | {cr} |")
    Lines += ["", "## Part D (the door's H2 and H3, numerically)", ""]
    for rung in (1, 2):
        d = Dd[rung]; mg = d["min_gap_rel"]
        Lines += [f"Rung {rung}: H2d {d['H2d']}, H3d {d['H3d']}, R2d {d['R2d']}, R3d {d['R3d']}; levels with an odd ground "
                  f"state: {d['odd_ground_levels'][:40]} ({len(d['odd_ground_levels'])}); smallest relative gap "
                  f"{mg['gap_rel']:.3g} at x = {mg['x']}.", ""]
        Lines += ["| x | μ₁ | μ₂ | ground | μ₁ even | μ₁ odd |", "|---|---|---|---|---|---|"]
        step = max(1, len(d["rows"]) // 30)
        for q in d["rows"][::step]:
            Lines.append(f"| {q['x']:.4f} | {q['mu1']:.4e} | {q['mu2']:.4e} | {q['ground']} | {q['even1']:.4e} | {q['odd1']:.4e} |")
        Lines.append("")
    Lines += ["## The series (every 10th level of D)", ""]
    for k, s in S.items():
        Lines += [f"rung {s['rung']} {s['sector']}:", "", "| x | μ₁ | d | C |", "|---|---|---|---|"]
        for i in range(0, len(s["D"]), 10):
            Lines.append(f"| {s['D'][i]:.4f} | {s['mu'][i]:.4e} | {s['d'][i]:.4e} | {s['C'][i]:.4g} |")
        Lines.append("")
    r3 = find(R, 1, "3.0000")
    if r3: Lines += [f"Reported: rung 1 μ₁^even at x = 3: {float(r3['even']['mu'][0]):.4e} (band pencil, 2026-10-30, at 2.99: 2.487e-08).", ""]
    open(os.path.join(rdir, "RESULTS.md"), "w").write("\n".join(Lines) + "\n")
    print(f"VERDICT: {verdict}", flush=True)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "polys_odd": stage_polys_odd(int(sys.argv[2]), sys.argv[3])
    elif cmd == "run":
        stage_run(sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8]),
                  sys.argv[9].split(","))
    elif cmd == "analyze": stage_analyze(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], sys.argv[6], sys.argv[7])
