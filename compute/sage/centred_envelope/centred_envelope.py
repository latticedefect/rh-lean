"""centred_envelope (registered: compute/receipts/2026-11-17_centred_envelope/proposal.md, commit a5d3e41fa, before
any computation; this generator committed before its run).

On the ground states stored by 2026-11-12_door_ground_states (rung 1 zeta, x = 1.5 ... 4; rung 2 Q(i), x = 2 ... 20),
the envelope E_x(s) = (T theta_x(s) / T theta_x(2)) * (Xi(2) / Xi(s)), T g(s) = int_{-a}^{a} g(w) e^((s - 1/2) w) dw,
a = (1/2) log x, on the grid K30 = {sigma + i tau : sigma in SIGMAS, tau = 0, 0.5, ..., 30}; K10 its part tau <= 10.
Xi: rung 1 xi(s) = s(s-1)/2 pi^(-s/2) Gamma(s/2) zeta(s); rung 2 xi(s) (4/pi)^((s+1)/2) Gamma((s+1)/2) L(s, chi_-4).
At s = 1 (sigma = 1, tau = 0) both targets are 1/2 (the limit; zeta's pole is not evaluated).

Uses letter_trial_distance (gl_nodes, theta_fn) unchanged.

Usage (repository root, `sage -python`):
  centred_envelope.py targets <targets.json>
  centred_envelope.py run <targets.json> <levels.jsonl> <rung> <all | x,x,...>
  centred_envelope.py controls <targets.json> <levels.jsonl> <controls.json>
  centred_envelope.py analyze <levels.jsonl> <controls.json> <receipt dir>
"""
import sys, os, json, time, math
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "letter_trial_distance"))
import letter_trial_distance as ltd

LADDER = "compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl"
CONV = "compute/receipts/2026-11-12_door_ground_states/data/conv.jsonl"
ZEROS = "compute/receipts/2026-11-12_breathing_ladder_2/data/zeros.json"
DPS = 50
NQ = 200                                   # Gauss-Legendre nodes on [-a, a]
SIGMAS = ["0.6", "0.75", "1", "1.5", "2", "3"]
NT30 = 61                                  # tau = k/2, k = 0 ... 60
NT10 = 21                                  # k <= 20
RESOLVED = "1e-12"
LINE = {1: ("2.0000", "3.0000", "4.0000"), 2: ("5.000", "10.000", "20.000")}
TRACE = [("0.75", 20), ("0.75", 40), ("1", 40), ("3", 0)]   # 0.75+10i, 0.75+20i, 1+20i, 3
NPROC = 12
FMT = {1: "{:.4f}", 2: "{:.3f}"}


def load(path, rung):
    rows = {}
    for line in open(path):
        r = json.loads(line)
        if r["rung"] == rung:
            rows[r["x"]] = r
    return rows


def points():
    """Every point at which a target is needed: K30, the line tau <= 10, and s = 2."""
    pts = [(sg, k) for sg in SIGMAS for k in range(NT30)]
    pts += [("0.5", k) for k in range(NT10)]
    return pts


def s_of(mp, sg, k):
    return mp.mpc(mp.mpf(sg), mp.mpf(k) / 2)


def target(mp, rung, s):
    if s == 1:
        return mp.mpc(mp.mpf(1) / 2)
    x = s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)
    if rung == 2:
        x *= (4 / mp.pi) ** ((s + 1) / 2) * mp.gamma((s + 1) / 2) * mp.dirichlet(s, [0, 1, 0, -1])
    return x


# ------------------------------------------------------------------ targets
def stage_targets(out):
    import mpmath as mp
    mp.mp.dps = DPS
    t0 = time.time()
    res = {}
    for rung in (1, 2):
        d = {}
        for sg, k in points() + [("2", 0)]:
            v = target(mp, rung, s_of(mp, sg, k))
            d[f"{sg}:{k}"] = [mp.nstr(v.real, DPS), mp.nstr(v.imag, DPS)]
        res[str(rung)] = d
        print(f"targets rung {rung}: {len(d)} points, {time.time() - t0:.0f}s", flush=True)
    json.dump(res, open(out, "w"))


# ------------------------------------------------------------------ one level
_TG = {}


def _init(tpath):
    import mpmath as mp
    mp.mp.dps = DPS
    raw = json.load(open(tpath))
    for rung, d in raw.items():
        _TG[int(rung)] = {key: mp.mpc(mp.mpf(v[0]), mp.mpf(v[1])) for key, v in d.items()}


def transform(mp, vec, xs):
    """T theta at s, as a function, from the stored coefficients (quadrature at NQ nodes)."""
    a = mp.log(mp.mpf(xs)) / 2
    g, _ = ltd.theta_fn(mp, vec, a)
    pts = [(a * u, a * wt, g(a * u)) for u, wt in ltd.gl_nodes(mp, NQ)]

    def T(s):
        e = s - mp.mpf(1) / 2
        return mp.fsum(wt * gv * mp.exp(e * w) for (w, wt, gv) in pts)
    return T, a


def envelope(mp, rung, vec, xs, with_line):
    tg = _TG[rung]
    T, a = transform(mp, vec, xs)
    T2 = T(mp.mpf(2))
    X2 = tg["2:0"]
    E, absT = {}, {}
    for sg in SIGMAS:
        for k in range(NT30):
            Tv = T(s_of(mp, sg, k))
            E[(sg, k)] = Tv / T2 * X2 / tg[f"{sg}:{k}"]
            absT[(sg, k)] = abs(Tv)
    line = {}
    if with_line:
        for k in range(NT10):
            line[k] = T(s_of(mp, "0.5", k)) / T2 * X2 / tg[f"0.5:{k}"]
    return E, absT, T2, line


def level(rung, xs, vec):
    import mpmath as mp
    mp.mp.dps = DPS
    t0 = time.time()
    E, absT, T2, line = envelope(mp, rung, vec, xs, xs in LINE[rung])
    tmax = max(absT.values())
    thr = mp.mpf(RESOLVED) * tmax
    fp = mp.fsum(E.values())
    out = {"rung": rung, "x": xs, "T2": mp.nstr(T2, 45),
           "fingerprint": [mp.nstr(fp.real, 45), mp.nstr(fp.imag, 45)],
           "E": {sg: [[float(E[(sg, k)].real), float(E[(sg, k)].imag)] for k in range(NT30)] for sg in SIGMAS},
           "resolved": {sg: "".join("1" if absT[(sg, k)] >= thr else "0" for k in range(NT30)) for sg in SIGMAS},
           "log10_absT_rel": {sg: [round(float(mp.log10(absT[(sg, k)] / tmax)), 2) for k in range(NT30)] for sg in SIGMAS}}
    if line:
        out["line"] = [[float(line[k].real), float(line[k].imag)] for k in range(NT10)]
    out["wall_s"] = round(time.time() - t0, 1)
    return out


def _task(arg):
    rung, xs, vec = arg
    return level(rung, xs, vec)


def stage_run(tpath, out, rung, which):
    rung = int(rung)
    rows = load(LADDER, rung)
    xs = sorted(rows, key=float) if which == "all" else which.split(",")
    args = [(rung, x, rows[x]["even"]["vec"][0]) for x in xs]
    t0 = time.time()
    with get_context("spawn").Pool(NPROC, initializer=_init, initargs=(tpath,)) as pool, open(out, "a") as f:
        for k, r in enumerate(pool.imap_unordered(_task, args, chunksize=1)):
            f.write(json.dumps(r) + "\n"); f.flush()
            if k % 20 == 0:
                e = r["E"]["0.75"][20]
                print(f"run rung {rung} {k + 1}/{len(xs)} x={r['x']} E(0.75+10i)={e[0]:.4g}{e[1]:+.4g}i {time.time() - t0:.0f}s",
                      flush=True)
    print(f"run done: rung {rung}, {len(xs)} levels, {time.time() - t0:.0f}s", flush=True)


# ------------------------------------------------------------------ controls
def read_levels(path):
    out = {}
    for line in open(path):
        r = json.loads(line)
        out[(r["rung"], r["x"])] = r
    return out


def ebox(r, kmax):
    """The envelope values and resolved flags on K10 (kmax = NT10) or K30 (kmax = NT30)."""
    vals = {}
    for sg in SIGMAS:
        for k in range(kmax):
            if r["resolved"][sg][k] == "1":
                vals[(sg, k)] = complex(*r["E"][sg][k])
    return vals


def stage_controls(tpath, lpath, out):
    import mpmath as mp
    mp.mp.dps = DPS
    _init(tpath)
    t0 = time.time()
    L = read_levels(lpath)
    ctl = {}
    # C1: quadrature against the Bessel series
    c1 = 0
    for rung, xs in ((1, "2.0000"), (1, "4.0000"), (2, "5.000"), (2, "20.000")):
        vec = load(LADDER, rung)[xs]["even"]["vec"][0]
        T, a = transform(mp, vec, xs)
        v = [mp.mpf(t) for t in vec]
        for s in (mp.mpc(0.75, 5), mp.mpc(3, 0), mp.mpc(1.5, 30)):
            y = (s - mp.mpf(1) / 2) * a
            pref = mp.sqrt(mp.pi / (2 * y))
            B = mp.fsum(v[i] * 2 * a * pref * mp.besseli(2 * i + mp.mpf(1) / 2, y) for i in range(len(v)))
            Q = T(s)
            c1 = max(c1, float(abs(Q - B) / abs(B)))
    ctl["C1_rel"] = c1
    # C2: the targets
    ctl["C2_xi2"] = float(abs(target(mp, 1, mp.mpf(2)) - mp.pi / 6))
    ctl["C2_L1"] = float(abs(mp.dirichlet(1, [0, 1, 0, -1]) - mp.pi / 4))
    c2r = 0
    for rung in (1, 2):
        for s in (mp.mpc(0.75, 10), mp.mpc(3, 20)):
            A, B = target(mp, rung, s), target(mp, rung, 1 - s)
            c2r = max(c2r, float(abs(A - B) / abs(A)))
    ctl["C2_refl_rel"] = c2r
    print(f"controls C1, C2 {time.time() - t0:.0f}s", flush=True)
    # C3: the 80-function ground states against the 64-function ones on K10
    conv = {}
    for line in open(CONV):
        r = json.loads(line)
        conv[(r["rung"], r["x"])] = r
    c3 = {}
    for (rung, xs), r80 in sorted(conv.items()):
        r80l = level(rung, xs, r80["even"]["vec"][0])
        e80, e64 = ebox(r80l, NT10), ebox(L[(rung, xs)], NT10)
        common = [p for p in e64 if p in e80]
        c3[f"{rung}:{xs}"] = max(abs(e80[p] - e64[p]) for p in common) / max(abs(e64[p]) for p in common)
    ctl["C3_rel"] = c3
    ctl["C3_max"] = max(c3.values())
    print(f"controls C3 {time.time() - t0:.0f}s", flush=True)
    # C4: the stored ground-state zero nearest the first target zero is a sign change of T theta on the line
    c4 = {}
    for rung, xs, z0 in ((1, "3.0000", 14.134725141734695), (1, "4.0000", 14.134725141734695),
                         (2, "10.000", 6.020948904697597), (2, "20.000", 6.020948904697597)):
        row = load(LADDER, rung)[xs]
        zs = row["even"]["zeros"][0]
        z = min(zs, key=lambda t: abs(t - z0))
        T, _ = transform(mp, row["even"]["vec"][0], xs)
        lo, hi = T(mp.mpc(0.5, mp.mpf(z) - mp.mpf("1e-6"))), T(mp.mpc(0.5, mp.mpf(z) + mp.mpf("1e-6")))
        c4[f"{rung}:{xs}"] = {"stored_zero": z, "sign_change": bool(lo.real * hi.real < 0),
                              "imag_rel": float(max(abs(lo.imag) / abs(lo.real), abs(hi.imag) / abs(hi.real)))}
    ctl["C4"] = c4
    # C5: reflection of the envelope
    c5 = 0
    for rung, xs in ((1, "3.0000"), (2, "10.000")):
        vec = load(LADDER, rung)[xs]["even"]["vec"][0]
        T, _ = transform(mp, vec, xs)
        T2 = T(mp.mpf(2))
        for s in (mp.mpc(0.75, 10), mp.mpc(3, 20)):
            Es = T(s) / T2 * target(mp, rung, mp.mpf(2)) / target(mp, rung, s)
            Er = T(1 - s) / T2 * target(mp, rung, mp.mpf(2)) / target(mp, rung, 1 - s)
            c5 = max(c5, float(abs(Es - Er) / abs(Es)))
    ctl["C5_rel"] = c5
    # C6: four levels per rung recomputed in reverse order
    c6 = 0
    for rung, xs_list in ((1, ["3.9000", "3.0000", "2.5000", "1.7500"]), (2, ["19.000", "12.500", "7.000", "3.000"])):
        rows = load(LADDER, rung)
        for xs in xs_list:
            r = level(rung, xs, rows[xs]["even"]["vec"][0])
            st = L[(rung, xs)]
            fa = mp.mpc(mp.mpf(r["fingerprint"][0]), mp.mpf(r["fingerprint"][1]))
            fb = mp.mpc(mp.mpf(st["fingerprint"][0]), mp.mpf(st["fingerprint"][1]))
            c6 = max(c6, float(abs(fa - fb) / abs(fb)),
                     float(abs(mp.mpf(r["T2"]) - mp.mpf(st["T2"])) / abs(mp.mpf(st["T2"]))))
    ctl["C6_rel"] = c6
    ctl["C1_pass"] = c1 <= 1e-30
    ctl["C2_pass"] = ctl["C2_xi2"] <= 1e-45 and ctl["C2_L1"] <= 1e-45 and c2r <= 1e-40
    ctl["C3_pass"] = ctl["C3_max"] <= 1e-3
    ctl["C4_pass"] = all(v["sign_change"] for v in c4.values())
    ctl["C5_pass"] = c5 <= 1e-30
    ctl["C6_pass"] = c6 <= 1e-40
    json.dump(ctl, open(out, "w"), indent=1)
    print(json.dumps(ctl, indent=1), flush=True)


# ------------------------------------------------------------------ analysis
def slope(xs, ys):
    lx = [math.log(x) for x in xs]; ly = [math.log(y) for y in ys]
    mx, my = sum(lx) / len(lx), sum(ly) / len(ly)
    return sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / sum((a - mx) ** 2 for a in lx)


def m_of(r, kmax):
    e = ebox(r, kmax)
    return max(abs(v - 1) for v in e.values()), sum(1 for sg in SIGMAS for k in range(kmax) if r["resolved"][sg][k] != "1")


def q_of(r1, r2, kmax):
    e1, e2 = ebox(r1, kmax), ebox(r2, kmax)
    common = [p for p in e1 if p in e2]
    return max(abs(e2[p] - e1[p]) for p in common) / max(abs(e2[p]) for p in common), NT10 * len(SIGMAS) - len(common) \
        if kmax == NT10 else NT30 * len(SIGMAS) - len(common)


def per_sigma(vals_fn, kmax):
    return {sg: vals_fn(sg, kmax) for sg in SIGMAS}


def part_z(rung, row, tz):
    zs = sorted(t for t in row["even"]["zeros"][0] if 0 < t <= 40)
    n = len(tz)
    mids = [tz[0] / 2] + [(tz[j] + tz[j + 1]) / 2 for j in range(n - 1)] + [40.0]
    counts = [sum(1 for z in zs if z <= M) for M in mids]
    jstar = -1
    for j, c in enumerate(counts):
        if c == j:
            jstar = j
        else:
            break
    jstar = max(jstar, 0)
    dist = []
    for m in range(1, jstar + 1):
        inside = [z for z in zs if mids[m - 1] < z <= mids[m]]
        dist.append(inside[0] - tz[m - 1])
    return {"n_zeros": len(zs), "n_targets": n, "counts": counts, "carried": jstar,
            "carried_height": tz[jstar - 1] if jstar > 0 else 0.0, "dist": dist}


def stage_analyze(lpath, cpath, R):
    L = read_levels(lpath)
    ctl = json.load(open(cpath))
    ctl_ok = all(ctl[f"C{i}_pass"] for i in range(1, 7))
    zj = json.load(open(ZEROS))
    tz = {1: sorted(zj["zeta"]), 2: sorted(zj["zeta"] + zj["L_chi4"])}
    os.makedirs(os.path.join(R, "data"), exist_ok=True)
    summ, per = {}, []
    for rung in (1, 2):
        xs = sorted([x for (rg, x) in L if rg == rung], key=float)
        lad = load(LADDER, rung)
        for x in xs:
            r = L[(rung, x)]
            m10, u10 = m_of(r, NT10); m30, u30 = m_of(r, NT30)
            row = {"rung": rung, "x": x, "m10": m10, "unres10": u10, "m30": m30, "unres30": u30,
                   "m10_sigma": {sg: max([abs(complex(*r["E"][sg][k]) - 1) for k in range(NT10) if r["resolved"][sg][k] == "1"],
                                         default=None) for sg in SIGMAS},
                   "trace": {f"{sg}:{k}": r["E"][sg][k] for sg, k in TRACE},
                   "partZ": part_z(rung, lad[x], tz[rung])}
            x2 = FMT[rung].format(2 * float(x))
            if (rung, x2) in L:
                row["q10"], row["q10_unres"] = q_of(r, L[(rung, x2)], NT10)
                row["q30"], row["q30_unres"] = q_of(r, L[(rung, x2)], NT30)
                row["q10_sigma"] = {}
                for sg in SIGMAS:
                    a = [complex(*r["E"][sg][k]) for k in range(NT10)]
                    b = [complex(*L[(rung, x2)]["E"][sg][k]) for k in range(NT10)]
                    ok = [k for k in range(NT10) if r["resolved"][sg][k] == "1" and L[(rung, x2)]["resolved"][sg][k] == "1"]
                    row["q10_sigma"][sg] = max(abs(b[k] - a[k]) for k in ok) / max(abs(b[k]) for k in ok) if ok else None
            if "line" in r:
                row["line"] = r["line"]
            per.append(row)
    with open(os.path.join(R, "data", "summary.jsonl"), "w") as f:
        for row in per:
            f.write(json.dumps(row) + "\n")
    by = {(row["rung"], row["x"]): row for row in per}
    q2 = [(float(row["x"]), row["q10"]) for row in per if row["rung"] == 2 and "q10" in row and 2.5 <= float(row["x"]) <= 10]
    m1 = [(float(row["x"]), row["m10"]) for row in per if row["rung"] == 1 and 2 <= float(row["x"]) <= 4]
    summ["q2_2.5"], summ["q2_10"] = by[(2, "2.500")]["q10"], by[(2, "10.000")]["q10"]
    summ["q1_1.5"], summ["q1_2"] = by[(1, "1.5000")]["q10"], by[(1, "2.0000")]["q10"]
    summ["slope_log_q2_[2.5,10]"] = slope(*zip(*q2))
    summ["m1_2"], summ["m1_4"] = by[(1, "2.0000")]["m10"], by[(1, "4.0000")]["m10"]
    summ["slope_log_m1_[2,4]"] = slope(*zip(*m1))
    summ["C3_max"] = ctl["C3_max"]
    HS = summ["q2_10"] <= summ["q2_2.5"] / 4 and summ["slope_log_q2_[2.5,10]"] < 0 and summ["q1_2"] < summ["q1_1.5"]
    RS = summ["q2_10"] >= summ["q2_2.5"]
    HC = summ["m1_4"] <= summ["m1_2"] / 2 and summ["slope_log_m1_[2,4]"] < 0
    RC = summ["m1_4"] >= summ["m1_2"]
    s_ok = ctl_ok and ctl["C3_max"] <= summ["q2_10"] / 4
    vS = ("positive" if HS else "negative" if RS else "inconclusive") if s_ok else "inconclusive"
    vC = ("positive" if HC else "negative" if RC else "inconclusive") if ctl_ok else "inconclusive"
    summ.update({"HS": HS, "RS": RS, "HC": HC, "RC": RC, "controls_pass": ctl_ok, "S_controls_ok": s_ok,
                 "verdict_S": vS, "verdict_C": vC})
    json.dump(summ, open(os.path.join(R, "data", "analysis.json"), "w"), indent=1)
    write_results(R, per, by, summ, ctl)
    print(json.dumps(summ, indent=1))


def g(v, p=4):
    return "—" if v is None else f"{v:.{p}g}"


def write_results(R, per, by, summ, ctl):
    with open(os.path.join(R, "RESULTS.md"), "w") as f:
        f.write(f"# centred_envelope — results (2026-11-17)\n\nVERDICT: S {summ['verdict_S']}; C {summ['verdict_C']}\n\n")
        f.write("Controls: " + ", ".join(f"{k} {g(ctl[k], 3)}" for k in ("C1_rel", "C2_xi2", "C2_L1", "C2_refl_rel", "C3_max",
                                                                        "C5_rel", "C6_rel")) +
                f", C4 {json.dumps(ctl['C4'])}, C3 per level {json.dumps({k: float(f'{v:.3g}') for k, v in ctl['C3_rel'].items()})} (" +
                ", ".join(f"C{i}_pass {ctl[f'C{i}_pass']}" for i in range(1, 7)) + ")\n\n")
        f.write(f"Part S: HS {summ['HS']}, RS {summ['RS']}: rung 2 q(2.5) = {g(summ['q2_2.5'])}, q(10) = {g(summ['q2_10'])}, "
                f"slope of log q on [2.5, 10] = {g(summ['slope_log_q2_[2.5,10]'])}; rung 1 q(1.5) = {g(summ['q1_1.5'])}, "
                f"q(2) = {g(summ['q1_2'])}; C3 max {g(summ['C3_max'], 3)} against q(10)/4 = {g(summ['q2_10'] / 4, 3)}.\n\n")
        f.write(f"Part C: HC {summ['HC']}, RC {summ['RC']}: rung 1 m(2) = {g(summ['m1_2'])}, m(4) = {g(summ['m1_4'])}, "
                f"slope of log m on [2, 4] = {g(summ['slope_log_m1_[2,4]'])}.\n\n")
        for rung, step in ((1, 10), (2, 10)):
            f.write(f"## Rung {rung}, every {step}th level\n\n")
            f.write("| x | m on K₁₀ | m on K₃₀ (unresolved) | q on K₁₀ | q on K₃₀ (unresolved) | E(0.75+10i) | E(0.75+20i) | E(1+20i) | E(3) | Part Z: zeros ≤ 40 / targets, carried height |\n")
            f.write("|---|---|---|---|---|---|---|---|---|---|\n")
            rows = [r for r in per if r["rung"] == rung]
            for i, r in enumerate(rows):
                if i % step and r["x"] not in LINE[rung]:
                    continue
                t = r["trace"]
                tr = [f"{t[k][0]:.4g}{t[k][1]:+.3g}i" for k in ("0.75:20", "0.75:40", "1:40", "3:0")]
                z = r["partZ"]
                f.write(f"| {r['x']} | {g(r['m10'])} | {g(r['m30'])} ({r['unres30']}) | {g(r.get('q10'))} | "
                        f"{g(r.get('q30'))} ({r.get('q30_unres', '—')}) | " + " | ".join(tr) +
                        f" | {z['n_zeros']} / {z['n_targets']}, {g(z['carried_height'], 6)} |\n")
            f.write("\nPer line σ, at the levels of the line rows (m on K₁₀; q on K₁₀ where defined):\n\n")
            f.write("| x | " + " | ".join(f"m σ={sg}" for sg in SIGMAS) + " | " + " | ".join(f"q σ={sg}" for sg in SIGMAS) + " |\n")
            f.write("|---|" + "---|" * (2 * len(SIGMAS)) + "\n")
            for xs in LINE[rung] + ((("1.5000", "1.7500") if rung == 1 else ("2.500", "4.000"))):
                r = by.get((rung, xs))
                if r is None:
                    continue
                qs = r.get("q10_sigma", {})
                f.write(f"| {xs} | " + " | ".join(g(r["m10_sigma"][sg]) for sg in SIGMAS) + " | " +
                        " | ".join(g(qs.get(sg)) for sg in SIGMAS) + " |\n")
            f.write("\nOn the line σ = ½ (reported; not tested): E(½ + iτ), τ = 0, 1, …, 10\n\n")
            f.write("| x | " + " | ".join(f"τ={k // 2}" for k in range(0, NT10, 2)) + " |\n")
            f.write("|---|" + "---|" * len(range(0, NT10, 2)) + "\n")
            for xs in LINE[rung]:
                r = by[(rung, xs)]
                f.write(f"| {xs} | " + " | ".join(f"{r['line'][k][0]:.4g}" for k in range(0, NT10, 2)) + " |\n")
            f.write("\nPart Z (stored ground-state zeros on (0, 40] against the target zeros), at the line rows' levels:\n\n")
            f.write("| x | counts below each midpoint (target count is the index) | carried | distances of carried zeros |\n|---|---|---|---|\n")
            for xs in LINE[rung]:
                z = by[(rung, xs)]["partZ"]
                f.write(f"| {xs} | {z['counts']} | {z['carried']} | {[float(f'{d:.3g}') for d in z['dist']]} |\n")
            f.write("\n")


if __name__ == "__main__":
    st = sys.argv[1]
    if st == "targets":
        stage_targets(sys.argv[2])
    elif st == "run":
        stage_run(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5])
    elif st == "controls":
        stage_controls(sys.argv[2], sys.argv[3], sys.argv[4])
    elif st == "analyze":
        stage_analyze(sys.argv[2], sys.argv[3], sys.argv[4])
