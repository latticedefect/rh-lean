"""breathing_ladder (registered: compute/receipts/2026-11-12_breathing_ladder/proposal.md, commit 6398b15f).
The low photon-free spectrum of the Weil form along a continuous ladder, on rung 1 (zeta) and rung 2 (Q(i): zeta * L(., chi_-4)):
swaps, avoided crossings with exchange of locked zeros, collapses, and whether zeta's zeros are captured on rung 2.

Uses unchanged (read end to end): widen_budget's _load, gl_nodes, legendre_vals, mangoldt and the body of `level` (copied below
as `level_real`, with a real level x and the prime powers m < x); dedekind_gaussian's arch_chi_mats and chi4.

Usage (repository root, `sage -python`):
  breathing_ladder.py zeros <zeros.json>                                         targets (zeta, L(chi_-4)) below 40, control C4
  breathing_ladder.py run <cache.json> <out.jsonl> <J> <dps> <N> <rung> <x,..>   one row per x (rung 1 or 2), parallel
  breathing_ladder.py analyze <out.jsonl> <zeros.json> <conv.jsonl> <repro.jsonl> <receipt dir>   tables and the verdict
"""
import sys, os, json, time, itertools
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'widen_budget'))
sys.path.insert(0, os.path.join(HERE, '..', 'dedekind_gaussian'))
import widen_budget as wb
import dedekind_gaussian as dg

NPROC = 14
TAU_MAX, TAU_STEP, DELTA = 40.0, 0.005, 0.05
NLOW = 4

# ---------------------------------------------------------------- targets
def stage_zeros(out):
    import mpmath as mp
    mp.mp.dps = 30
    zz = []
    n = 1
    while True:
        g = float(mp.zetazero(n).imag)
        if g > TAU_MAX: break
        zz.append(g); n += 1
    chi = [0, 1, 0, -1]
    def F(t):
        s = mp.mpf(1) / 2 + 1j * mp.mpf(t)
        return mp.re((mp.mpf(4) / mp.pi) ** ((s + 1) / 2) * mp.gamma((s + 1) / 2) * mp.dirichlet(s, chi))
    lz = []
    t, ft = 0.05, F(0.05)
    while t < TAU_MAX:
        t2 = t + 0.05; f2 = F(t2)
        if ft * f2 < 0:
            r = mp.findroot(F, (t, t2), solver='anderson')
            lz.append(float(r))
        t, ft = t2, f2
    c4 = abs(lz[0] - 6.020948904697597)
    json.dump({"zeta": zz, "L_chi4": lz, "C4_first_L_zero_err": c4}, open(out, "w"), indent=1)
    print(f"zeta zeros < 40: {len(zz)}; L(chi_-4) zeros < 40: {len(lz)}; first L zero {lz[0]:.12f} (C4 err {c4:.1e})", flush=True)

# ---------------------------------------------------------------- matrices at a real level
def level_real(mp, data, nodes, xs, J):
    """widen_budget.level with x real (given as a string): G, Ar, {m: Pr_m} for prime powers m < x, pole vector c."""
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
        P = wb.legendre_vals(mp, u, 2 * J); h = mp.cosh(a * u / 2)
        for i in range(J): c[i] += w * P[2 * i] * h
    c = mp.matrix([a * t for t in c])
    return {"a": a, "G": G, "Ar": Ar, "Pr": Pr, "c": c}

def cmin_all(mp, M, G, c, nlow):
    """widen_budget.cmin returning the lowest nlow eigenvalues on {c^T v = 0} and their G-normalised eigenvectors."""
    J = M.rows
    L = mp.cholesky(G); Li = mp.inverse(L)
    B = Li * M * Li.T; B = (B + B.T) / 2
    b = Li * c; nb2 = mp.fsum(b[i] ** 2 for i in range(J))
    hv = b.copy(); hv[0] += mp.sign(b[0]) * mp.sqrt(nb2)
    H = mp.eye(J) - 2 * (hv * hv.T) / mp.fsum(hv[i] ** 2 for i in range(J))
    C = H * B * H
    Cs = mp.matrix(J - 1, J - 1)
    for i in range(1, J):
        for j in range(1, J): Cs[i - 1, j - 1] = C[i, j]
    Cs = (Cs + Cs.T) / 2
    E, Q = mp.eigsy(Cs)
    order = sorted(range(J - 1), key=lambda k: E[k])[:nlow]
    vals, vecs = [], []
    for k in order:
        y = mp.matrix(J, 1)
        for i in range(1, J): y[i] = Q[i - 1, k]
        v = Li.T * (H * y)
        vals.append(E[k]); vecs.append([v[i] for i in range(J)])
    return vals, vecs

def transform_zeros(a, v):
    """zeros of ghat(tau) = sum_i v_i 2a (-1)^i j_{2i}(a tau) on (0, TAU_MAX] (float64)."""
    import numpy as np
    from scipy.special import spherical_jn
    J = len(v)
    sgn = np.array([(-1) ** i for i in range(J)], dtype=float)
    vv = np.array(v, dtype=float) * sgn * 2 * a
    def gh(t):
        t = np.atleast_1d(t)
        return np.array([spherical_jn(2 * i, a * t) for i in range(J)]).T @ vv
    ts = np.arange(TAU_STEP, TAU_MAX + TAU_STEP / 2, TAU_STEP)
    f = gh(ts)
    zs = []
    for k in np.nonzero(np.sign(f[:-1]) * np.sign(f[1:]) < 0)[0]:
        lo, hi, flo = ts[k], ts[k + 1], f[k]
        for _ in range(40):
            mid = (lo + hi) / 2; fm = gh(mid)[0]
            if flo * fm <= 0: hi = mid
            else: lo, flo = mid, fm
        zs.append(float((lo + hi) / 2))
    return zs

def _task(task):
    import mpmath as mp
    cache, xs, J, dps, N, rung = task
    mp.mp.dps = dps
    t0 = time.time()
    data = wb._load(cache, mp, J)
    nodes = wb.gl_nodes(mp, N)
    L = level_real(mp, data, nodes, xs, J)
    G, Ar, Pr, c, a = L["G"], L["Ar"], L["Pr"], L["c"], L["a"]
    M = Ar.copy()
    two = None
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
    vals, vecs = cmin_all(mp, M, G, c, NLOW)
    af = float(a)
    zeros = [transform_zeros(af, [float(t) for t in v]) for v in vecs]
    return {"rung": rung, "x": xs, "J": J, "dps": dps, "N": N, "a": af, "primes": sorted(Pr.keys()),
            "lam": [mp.nstr(t, 40) for t in vals], "vec": [[float(t) for t in v] for v in vecs], "zeros": zeros,
            "archchi_twoways_rel": two, "wall_s": round(time.time() - t0, 1)}

def stage_run(cache, out, J, dps, N, rung, xs):
    tasks = [(cache, x, J, dps, N, rung) for x in xs]
    t0 = time.time()
    with get_context('spawn').Pool(min(NPROC, len(tasks))) as pool, open(out, "a") as f:
        for k, r in enumerate(pool.imap_unordered(_task, tasks, chunksize=1)):
            f.write(json.dumps(r) + "\n"); f.flush()
            if k % 20 == 0:
                print(f"rung {rung} x={r['x']} J={J}: lam1 {float(r['lam'][0]):.4e} ({r['wall_s']}s; {k + 1}/{len(tasks)}, "
                      f"{time.time() - t0:.0f}s)", flush=True)

# ---------------------------------------------------------------- analysis
def overlap(r1, r2):
    """|int g_i g'_j dw| for ranks i, j (both G-normalised), on the common interval, Gauss-Legendre (float64)."""
    import numpy as np
    from numpy.polynomial import legendre as Lg
    am = min(r1["a"], r2["a"])
    xg, wg = Lg.leggauss(160)
    w = am * xg; wt = am * wg
    def vals(r):
        J = len(r["vec"][0])
        u = w / r["a"]
        P = np.array([Lg.legval(u, [0] * (2 * i) + [1]) for i in range(J)])
        return np.array(r["vec"]) @ P
    g1, g2 = vals(r1), vals(r2)
    return np.abs((g1 * wt) @ g2.T)

def composition(r, k, Z):
    zs = r["zeros"][k]
    lock = lambda targets: tuple(sorted(round(t, 4) for t in targets if zs and min(abs(z - t) for z in zs) <= DELTA))
    return lock(Z["zeta"]), lock(Z["L_chi4"])

def analyze_rung(R, Z):
    import numpy as np
    R = sorted(R, key=lambda r: float(r["x"]))
    xs = [float(r["x"]) for r in R]
    lam = [[float(t) for t in r["lam"]] for r in R]
    perms = list(itertools.permutations(range(NLOW)))
    swaps, minself = [], 1.0
    for k in range(len(R) - 1):
        O = overlap(R[k], R[k + 1])
        minself = min(minself, float(min(O[i, i] for i in range(NLOW))))
        best = max(perms, key=lambda p: sum(O[i, p[i]] for i in range(NLOW)))
        if best != tuple(range(NLOW)):
            swaps.append({"x": xs[k], "x_next": xs[k + 1], "perm": best,
                          "overlaps": [round(float(O[i, best[i]]), 4) for i in range(NLOW)]})
    comp = [[composition(r, k, Z) for k in range(NLOW)] for r in R]
    crossings = []
    for rr in range(NLOW - 1):
        gap = [lam[k][rr + 1] - lam[k][rr] for k in range(len(R))]
        for k in range(4, len(R) - 4):
            if gap[k] < gap[k - 1] and gap[k] < gap[k + 1]:
                below_r, below_r1 = comp[k - 4][rr], comp[k - 4][rr + 1]
                above_r, above_r1 = comp[k + 4][rr], comp[k + 4][rr + 1]
                exch = (below_r == above_r1 and below_r1 == above_r and below_r != below_r1
                        and (below_r != ((), ()) or below_r1 != ((), ())))
                crossings.append({"x": xs[k], "ranks": [rr + 1, rr + 2], "gap": gap[k], "exchange": exch,
                                  "below": [below_r, below_r1], "above": [above_r, above_r1]})
    locked_any = {"zeta": set(), "L": set()}
    first_lock = {}
    for k, r in enumerate(R):
        for kk in range(NLOW):
            zl, ll = comp[k][kk]
            locked_any["zeta"].update(zl); locked_any["L"].update(ll)
        zl, ll = comp[k][0]
        for t in zl: first_lock.setdefault(("zeta", t), xs[k])
        for t in ll: first_lock.setdefault(("L", t), xs[k])
    ll1 = np.log(np.maximum(np.array([l[0] for l in lam]), 1e-300))
    slope = np.diff(ll1) / np.diff(xs)
    steep = [xs[k] for k in range(1, len(slope) - 1) if slope[k] < slope[k - 1] and slope[k] < slope[k + 1]]
    return {"xs": xs, "lam": lam, "swaps": swaps, "min_self_overlap": minself, "crossings": crossings,
            "locked_any": {k: sorted(v) for k, v in locked_any.items()},
            "ground_first_lock": {f"{k[0]} {k[1]}": v for k, v in sorted(first_lock.items(), key=lambda kv: kv[1])},
            "steepest_falls_log_lam1": steep, "comp": comp}

def stage_analyze(out, zfile, conv, repro, rdir):
    R = [json.loads(l) for l in open(out) if l.strip()]
    Z = json.load(open(zfile))
    C = [json.loads(l) for l in open(conv) if l.strip()]
    P = [json.loads(l) for l in open(repro) if l.strip()]
    ctl, fail = {}, []
    ref2 = {"3": 1.5075, "4": 1.4407, "5": 1.1820, "6": 0.36647}
    for xs, v in ref2.items():
        r = next((r for r in R if r["rung"] == 2 and abs(float(r["x"]) - float(xs)) < 1e-9), None)
        e = abs(float(r["lam"][0]) - v) / v if r else float("inf")
        ctl[f"C1_rung2_x{xs}"] = e
        if e > 2e-3: fail.append(f"C1 rung 2 x={xs}: {e:.1e}")
    r = next((r for r in R if r["rung"] == 1 and abs(float(r["x"]) - 3) < 1e-9), None)
    e = abs(float(r["lam"][0]) - 9.4510e-4) / 9.4510e-4 if r else float("inf")
    ctl["C1_rung1_x3"] = e
    if e > 2e-3: fail.append(f"C1 rung 1 x=3: {e:.1e}")
    c2 = 0.0; c2z = 0.0
    for c in C:
        base = next((r for r in R if r["rung"] == c["rung"] and abs(float(r["x"]) - float(c["x"])) < 1e-9), None)
        if base is None: fail.append(f"C2 missing base {c['rung']} {c['x']}"); continue
        for k in range(NLOW):
            c2 = max(c2, abs(float(c["lam"][k]) - float(base["lam"][k])) / abs(float(c["lam"][k])))
            zc, zb = c["zeros"][k], base["zeros"][k]
            for z in zc:
                if z < TAU_MAX - 1:
                    c2z = max(c2z, min([abs(z - y) for y in zb], default=99.0))
    ctl["C2_lam_rel"] = c2; ctl["C2_zero_abs"] = c2z
    if c2 > 1e-2: fail.append(f"C2 eigenvalues J48 vs J64 {c2:.1e}")
    if c2z > 1e-2: fail.append(f"C2 zeros J48 vs J64 {c2z:.1e}")
    two = max((r["archchi_twoways_rel"] for r in R if r["rung"] == 2), default=0.0)
    ctl["C3_archchi"] = two
    if two > 1e-20: fail.append(f"C3 {two:.1e}")
    ctl["C4_L_zero"] = Z["C4_first_L_zero_err"]
    if Z["C4_first_L_zero_err"] > 1e-9: fail.append("C4")
    c5 = 0.0
    for p in P:
        base = next(r for r in R if r["rung"] == p["rung"] and r["x"] == p["x"])
        c5 = max(c5, max(abs(float(p["lam"][k]) - float(base["lam"][k])) for k in range(NLOW)))
    ctl["C5_repro"] = c5
    if c5 > 1e-40: fail.append(f"C5 {c5:.1e}")
    A = {rung: analyze_rung([r for r in R if r["rung"] == rung], Z) for rung in (1, 2)}
    A2 = A[2]
    nexch = sum(1 for c in A2["crossings"] if c["exchange"])
    H1 = nexch >= 2
    zeta_lt26 = [round(t, 4) for t in Z["zeta"] if t < 26]
    H2 = all(t in A2["locked_any"]["zeta"] for t in zeta_lt26)
    R1 = (not A2["swaps"]) and A2["min_self_overlap"] >= 0.95
    R2 = round(Z["zeta"][0], 4) not in A2["locked_any"]["zeta"]
    verdict = ("inconclusive (control failed: " + "; ".join(fail) + ")") if fail else \
        ("positive" if (H1 and H2) else ("negative" if (R1 or R2) else "inconclusive"))
    json.dump({"controls": ctl, "fail": fail, "verdict": verdict, "H1": H1, "H2": H2, "R1": R1, "R2": R2,
               "analysis": {str(k): {kk: vv for kk, vv in v.items() if kk != "comp"} for k, v in A.items()}},
              open(os.path.join(rdir, "data", "analysis.json"), "w"), indent=1, default=str)
    L = [f"# breathing_ladder — results (2026-11-12)", "", f"VERDICT: {verdict}", "",
         "Controls: " + ", ".join(f"{k} {v:.1e}" for k, v in ctl.items()) + (" (PASS)" if not fail else " (FAIL)"), "",
         f"H1 (≥ 2 avoided crossings with exchange on rung 2): {H1} ({nexch} found). H2 (ζ's zeros below 26 locked on rung 2): "
         f"{H2} (locked: {A2['locked_any']['zeta']}). R1 (no swap on rung 2): {R1}. R2 (γ₁ never locked on rung 2): {R2}.", ""]
    for rung in (2, 1):
        a = A[rung]
        L += [f"## Rung {rung} ({'ℚ(i)' if rung == 2 else 'ζ'})", "",
              f"{len(a['xs'])} levels {a['xs'][0]} … {a['xs'][-1]}; swaps: {len(a['swaps'])}; minimum self-overlap of ranks 1–4 between "
              f"consecutive levels: {a['min_self_overlap']:.4f}; avoided crossings (local gap minima): {len(a['crossings'])}, "
              f"with exchange: {sum(1 for c in a['crossings'] if c['exchange'])}.", "",
              f"Zeros locked by ranks 1–4 somewhere: ζ {a['locked_any']['zeta']}; L(χ₋₄) {a['locked_any']['L']}.", "",
              f"The ground state's first lock on each zero (level): {a['ground_first_lock']}.", "",
              f"Steepest falls of log λ₁ (levels): {[round(v, 4) for v in a['steepest_falls_log_lam1']][:40]}.", "",
              "| x | λ₁ | λ₂ | λ₃ | λ₄ | rank 1 locks (ζ; L) | rank 2 locks (ζ; L) |", "|---|---|---|---|---|---|---|"]
        step = max(1, len(a["xs"]) // 40)
        R_r = sorted([r for r in R if r["rung"] == rung], key=lambda r: float(r["x"]))
        for k in range(0, len(a["xs"]), step):
            l = a["lam"][k]
            c1 = composition(R_r[k], 0, Z); c2_ = composition(R_r[k], 1, Z)
            L.append(f"| {a['xs'][k]:.4f} | {l[0]:.4e} | {l[1]:.4e} | {l[2]:.4e} | {l[3]:.4e} | {c1[0]}; {c1[1]} | {c2_[0]}; {c2_[1]} |")
        L += ["", "Avoided crossings:", ""] + [
            f"- x = {c['x']:.4f}, ranks {c['ranks']}, gap {c['gap']:.3e}, exchange {c['exchange']}: below {c['below']}, above {c['above']}"
            for c in a["crossings"][:60]] + ["", "Swaps:", ""] + [
            f"- {s['x']:.4f} → {s['x_next']:.4f}: {s['perm']} (overlaps {s['overlaps']})" for s in a["swaps"][:60]] + [""]
    open(os.path.join(rdir, "RESULTS.md"), "w").write("\n".join(L) + "\n")
    print(f"VERDICT: {verdict}", flush=True)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "zeros": stage_zeros(sys.argv[2])
    elif cmd == "run":
        stage_run(sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]),
                  sys.argv[8].split(","))
    elif cmd == "analyze": stage_analyze(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], sys.argv[6])
