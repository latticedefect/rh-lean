"""sampled_polya (registered: compute/receipts/2026-11-12_sampled_polya/proposal.md, commit 81a20398).
The sampled Polya kernel as Lee-Yang coefficients: Q(z) = sum_k Phi(sigma (k - N/2)) z^k, Phi = RH.Thesis.Polya.Phi.
Are all roots on the unit circle; is each on-circle Q with N <= 14 a ferromagnet's diagonal partition function (the inverse fit of
leeyang_tied_scale, with the exact Jacobian); how close is the centred approximant to Xi/Xi(0) on |t| <= 10.

The inverse fit repeats leeyang_tied_scale's `solve` (read end to end): same residual, bounds, method, tolerances, max_nfev, 12 starts
drawn in order from one seeded generator, the best start the first with the smallest residual; changed: the cut is computed as
Sep @ J (Sep[S, (i, j)] = 1 when S separates i and j; equal to its einsum), and the exact Jacobian is passed (control C5).

Usage (repository root, `sage -python`):
  sampled_polya.py roots <out.jsonl>                       every grid point (L, N): root count, polyroots (N <= 64), E, zeros
  sampled_polya.py fit <roots.jsonl> <out.jsonl>           the inverse fit at every on-circle point with N <= 14
  sampled_polya.py controls <out.json>                     C1, C2, C5
  sampled_polya.py analyze <roots.jsonl> <fit.jsonl> <controls.json> <receipt dir>
"""
import sys, os, json, time
from math import comb
from multiprocessing import get_context
import numpy as np

NPROC = 4
LS = [0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0]
NS = [4, 6, 8, 10, 12, 14, 16, 24, 32, 48, 64, 96, 128, 192, 256]
DPS_T, DPS_ROOTS, DPS_E = 120, 150, 40
NSTART = 12
NFIT_MAX = 14

# ---------------------------------------------------------------- Phi and the polynomial (mpmath)
def phi_series(mp, u):
    """the series of RH.Thesis.Polya.Phi at u (no symmetry used); terms while pi n^2 e^{2u} <= dps log 10 + 50."""
    u = mp.mpf(u)
    e2 = mp.exp(2 * u); a = mp.exp(9 * u / 2); b = mp.exp(5 * u / 2)
    lim = mp.mp.dps * mp.log(10) + 50
    s = mp.mpf(0); n = 1
    while mp.pi * n * n * e2 <= lim:
        n2 = mp.mpf(n) ** 2
        s += (2 * mp.pi ** 2 * n2 ** 2 * a - 3 * mp.pi * n2 * b) * mp.exp(-mp.pi * n2 * e2)
        n += 1
    return s

def Phi(mp, u):
    u = mp.mpf(u)
    return phi_series(mp, -u if u < 0 else u)

def coeffs(mp, L, N):
    """a_k = Phi(sigma (k - N/2)), k = 0..N, sigma = 2L/N (half computed, mirrored: Phi is even)."""
    sig = 2 * mp.mpf(L) / N
    half = [Phi(mp, sig * j) for j in range(N // 2 + 1)]           # u = sigma j, j = k - N/2 >= 0
    return [half[abs(k - N // 2)] for k in range(N + 1)], sig

def T_eval(mp, c, theta):
    """T(theta) = c_0 + 2 sum_{j>=1} c_j cos(j theta) = sum d_j T_j(cos theta), Clenshaw; c_j = a_{N/2+j}."""
    x = mp.cos(theta)
    n = len(c) - 1
    b1 = b2 = mp.mpf(0)
    for j in range(n, 0, -1):
        b1, b2 = 2 * c[j] + 2 * x * b1 - b2, b1
    return c[0] + x * b1 - b2

def sign_count(mp, c, M):
    th = [mp.pi * (i + mp.mpf(1) / 2) / M for i in range(M)]
    v = [T_eval(mp, c, t) for t in th]
    br = [(th[i], th[i + 1]) for i in range(M - 1) if (v[i] > 0) != (v[i + 1] > 0) and v[i] != 0 and v[i + 1] != 0]
    return len(br), br

def bisect(mp, c, lo, hi, it=60):
    flo = T_eval(mp, c, lo)
    for _ in range(it):
        mid = (lo + hi) / 2; fm = T_eval(mp, c, mid)
        if (fm > 0) == (flo > 0): lo, flo = mid, fm
        else: hi = mid
    return (lo + hi) / 2

def cheb_to_mono(mp, d):
    """monomial coefficients (lowest first) of sum_j d_j T_j(x), exact Chebyshev recurrences in mp."""
    n = len(d) - 1
    Tm = [[mp.mpf(1)], [mp.mpf(0), mp.mpf(1)]]
    for j in range(2, n + 1):
        a, b = Tm[-1], Tm[-2]
        t = [mp.mpf(0)] * (j + 1)
        for i, v in enumerate(a): t[i + 1] += 2 * v
        for i, v in enumerate(b): t[i] -= v
        Tm.append(t)
    out = [mp.mpf(0)] * (n + 1)
    for j in range(n + 1):
        for i, v in enumerate(Tm[j]): out[i] += d[j] * v
    return out

def roots_R(mp, c):
    """the N/2 roots x of R (T(theta) = R(cos theta)); each gives the pair z = x +- sqrt(x^2 - 1) of Q."""
    d = [c[0]] + [2 * t for t in c[1:]]
    mono = cheb_to_mono(mp, d)
    coef = list(reversed(mono))
    try:
        xs, err = mp.polyroots(coef, maxsteps=4000, extraprec=400, error=True)
        how = "polyroots"
    except Exception as e:                                         # fallback: companion matrix eigenvalues
        n = len(coef) - 1
        C = mp.matrix(n, n)
        for i in range(1, n): C[i, i - 1] = 1
        for i in range(n): C[i, n - 1] = -coef[n - i] / coef[0]
        xs = mp.eig(C, left=False, right=False); err = None; how = f"eig ({type(e).__name__})"
    out = []
    for x in xs:
        z = x + mp.sqrt(x * x - 1)
        lz = mp.log(abs(z))
        out.append({"x": [mp.nstr(mp.re(x), 25), mp.nstr(mp.im(x), 5)], "log_abs_z": float(abs(lz)),
                    "angle": float(abs(mp.arg(z)))})
    return out, (float(err) if err is not None else None), how

# ---------------------------------------------------------------- Xi on the tied-scale grid
_XI = {}
def xi_grid(mp):
    if "g" not in _XI:
        with mp.workdps(30):
            def xi_line(t):
                s = mp.mpf(1) / 2 + 1j * t
                return s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)
            X0 = xi_line(0)
            G = [r * np.exp(2j * np.pi * k / 24) for r in np.arange(0, 10.0001, 0.5) for k in range(24)]
            XG = np.array([complex(xi_line(mp.mpc(t.real, t.imag)) / X0) for t in G])
            _XI["g"] = (G, XG, float(np.max(np.abs(XG))))
    return _XI["g"]

GAMMA = [14.134725141734693, 21.022039638771555, 25.010857580145688, 30.424876125859513, 32.935061587739189]

def E_err(mp, c, sig):
    G, XG, XM = xi_grid(mp)
    with mp.workdps(DPS_E):
        T0 = c[0] + 2 * mp.fsum(c[1:])
        W = []
        for t in G:
            tt = mp.mpc(t.real, t.imag) * sig
            W.append(complex((c[0] + 2 * mp.fsum(c[j] * mp.cos(j * tt) for j in range(1, len(c)))) / T0))
    return float(np.max(np.abs(np.array(W) - XG)) / XM)

def _roots_task(task):
    import mpmath as mp
    L, N = task
    t0 = time.time()
    mp.mp.dps = DPS_ROOTS
    a, sig = coeffs(mp, L, N)
    row = {"L": L, "N": N, "sigma": float(sig)}
    ratio = [a[k] / a[0] for k in range(N + 1)]
    row["necessary"] = bool(all(r > 0 for r in ratio) and all(ratio[k] <= comb(N, k) * (1 + mp.mpf(10) ** -30) for k in range(N + 1)))
    viol = [k for k in range(N + 1) if ratio[k] > comb(N, k)]
    row["nec_first_violation_k"] = viol[0] if viol else None
    row["log10_a_mid_over_a0"] = float(mp.log10(ratio[N // 2]))
    row["log10_binom_mid"] = float(mp.log10(comb(N, N // 2)))
    c = a[N // 2:]                                                  # c_j = a_{N/2 + j}
    if N <= 64:
        rr, err, how = roots_R(mp, c)
        onc = [r for r in rr if r["log_abs_z"] < 1e-30]
        off = [r for r in rr if r["log_abs_z"] >= 1e-30]
        row["poly"] = {"how": how, "err": err, "n_on": 2 * len(onc), "off": off,
                       "max_log_abs_z_on": max([r["log_abs_z"] for r in onc] or [0.0])}
    mp.mp.dps = DPS_T
    cT = [mp.mpf(t) for t in c]
    n1, br = sign_count(mp, cT, 40 * N)
    row["n_c"] = 2 * n1
    if N > 64:
        n4, _ = sign_count(mp, cT, 160 * N)
        row["n_c_160"] = 2 * n4
    row["on_circle"] = row["n_c"] == N
    zs = []
    for lo, hi in br:
        if hi / sig > GAMMA[-1] + 10: break
        zs.append(float(bisect(mp, cT, lo, hi) / sig))
    row["t_zeros_low"] = zs
    errs = []
    for g in GAMMA:
        if g < float(mp.pi / sig) and zs: errs.append(min(abs(z - g) for z in zs))
    row["zero_err"] = max(errs) if errs else None
    row["n_gamma_compared"] = len(errs)
    row["E"] = E_err(mp, cT, float(sig))
    row["wall_s"] = round(time.time() - t0, 1)
    return row

def stage_roots(out):
    tasks = [(L, N) for L in LS for N in NS]
    tasks.sort(key=lambda t: -t[1])
    t0 = time.time()
    with get_context('spawn').Pool(NPROC) as pool, open(out, "w") as f:
        for k, r in enumerate(pool.imap_unordered(_roots_task, tasks, chunksize=1)):
            f.write(json.dumps(r) + "\n"); f.flush()
            pol = f" poly on {r['poly']['n_on']}" if "poly" in r else f" n_c_160 {r.get('n_c_160')}"
            print(f"L={r['L']} N={r['N']}: n_c {r['n_c']}/{r['N']}{pol} nec {r['necessary']} E {r['E']:.3e} "
                  f"zero_err {r['zero_err']} ({r['wall_s']}s; {k + 1}/{len(tasks)}, {time.time() - t0:.0f}s)", flush=True)

# ---------------------------------------------------------------- the inverse fit (numpy, scipy)
def setup(N):
    X = ((np.arange(2 ** N)[:, None] >> np.arange(N)) & 1).astype(float)
    sizes = X.sum(1).astype(int)
    iu = np.triu_indices(N, 1)
    Sep = (X[:, iu[0]] != X[:, iu[1]]).astype(float)
    H = np.zeros((2 ** N, N + 1)); H[np.arange(2 ** N), sizes] = 1.0
    return X, sizes, iu, Sep, H

def a_of(x, S):
    X, sizes, iu, Sep, H = S
    w = np.exp(-2.0 * (Sep @ x))
    return H.T @ w, w

def jac_a(x, S):
    X, sizes, iu, Sep, H = S
    a, w = a_of(x, S)
    return a, -2.0 * (H.T @ (w[:, None] * Sep))

def solve(target, N, seed, S=None):
    from scipy.optimize import least_squares
    S = S or setup(N)
    lt = np.log(target[1:N])
    rng = np.random.default_rng(seed); best = None; P = len(S[2][0])
    def f(x): return np.log(a_of(x, S)[0][1:N]) - lt
    def jf(x):
        a, Ja = jac_a(x, S)
        return Ja[1:N] / a[1:N, None]
    for _ in range(NSTART):
        x0 = rng.uniform(0, 1, P)
        r = least_squares(f, x0, jac=jf, bounds=(0, np.inf), method="trf", xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
        res = float(np.max(np.abs(r.fun)))
        if best is None or res < best[0]:
            best = (res, r.x.copy(), int(r.nfev))
    return best[0], best[1], a_of(best[1], S)[0], best[2]

def _fit_task(task):
    import mpmath as mp
    L, N = task
    t0 = time.time()
    mp.mp.dps = DPS_ROOTS
    a, sig = coeffs(mp, L, N)
    tgt = np.array([float(a[k] / a[0]) for k in range(N + 1)])
    res, J, ah, nfev = solve(tgt, N, 20261112 + 1000 * round(100 * L) + N)
    ang_t = np.sort(np.abs(np.angle(np.roots(tgt[::-1]))))[::2]
    ang_f = np.sort(np.abs(np.angle(np.roots(ah[::-1]))))[::2]
    pos = J[J > 1e-14]
    return {"L": L, "N": N, "sigma": float(sig), "residual": res, "solved": res <= 1e-8, "failed": res > 1e-4,
            "angle_err": float(np.max(np.abs(ang_t - ang_f))) if len(ang_t) == len(ang_f) else None,
            "J_min_pos": float(pos.min()) if len(pos) else 0.0, "J_zero": int(np.sum(J <= 1e-14)), "J_max": float(J.max()),
            "nfev_best": nfev, "J": [float(t) for t in J], "wall_s": round(time.time() - t0, 1)}

def stage_fit(roots, out):
    R = [json.loads(l) for l in open(roots) if l.strip()]
    tasks = [(r["L"], r["N"]) for r in R if r["N"] <= NFIT_MAX and r["on_circle"]]
    tasks.sort(key=lambda t: -t[1])
    t0 = time.time()
    with get_context('spawn').Pool(min(NPROC, max(1, len(tasks)))) as pool, open(out, "w") as f:
        for k, r in enumerate(pool.imap_unordered(_fit_task, tasks, chunksize=1)):
            f.write(json.dumps(r) + "\n"); f.flush()
            print(f"fit L={r['L']} N={r['N']}: r {r['residual']:.2e} angle {r['angle_err']} J_min {r['J_min_pos']:.2e} "
                  f"#0 {r['J_zero']} J_max {r['J_max']:.3f} ({r['wall_s']}s; {k + 1}/{len(tasks)}, {time.time() - t0:.0f}s)", flush=True)

# ---------------------------------------------------------------- controls
def stage_controls(out):
    import mpmath as mp
    res = {}
    mp.mp.dps = 60
    us = [mp.mpf(u) for u in ("0.1", "0.3", "0.6", "1.0")]
    res["C1"] = max(float(abs(phi_series(mp, u) - phi_series(mp, -u)) / abs(phi_series(mp, u))) for u in us)
    mp.mp.dps = DPS_T
    a, sig = coeffs(mp, 3, 600)
    c = a[300:]
    def xi_line(t):
        s = mp.mpf(1) / 2 + 1j * mp.mpf(t)
        return mp.re(s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s))
    c2 = []
    for t in ("0", "5", "20"):
        v = 2 * sig * T_eval(mp, c, sig * mp.mpf(t)); x = xi_line(t)
        c2.append(float(abs(v - x) / abs(x)))
    g1 = mp.zetazero(1).imag
    z1 = float(abs(2 * sig * T_eval(mp, c, sig * g1)) / abs(xi_line(0)))
    res["C2_rel"] = max(c2); res["C2_at_gamma1"] = z1
    N0 = 10; S0 = setup(N0)
    J0 = np.random.default_rng(7).uniform(0, 1, len(S0[2][0]))
    a0 = a_of(J0, S0)[0]
    rc, _, _, _ = solve(a0, N0, 7, S0)
    res["C5_solver"] = rc
    _, Ja = jac_a(J0, S0)
    h = 1e-6; Jfd = np.zeros_like(Ja)
    for p in range(len(J0)):
        e = np.zeros_like(J0); e[p] = h
        Jfd[:, p] = (a_of(J0 + e, S0)[0] - a_of(J0 - e, S0)[0]) / (2 * h)
    res["C5_jac_rel"] = float(np.max(np.abs(Ja - Jfd)) / np.max(np.abs(Ja)))
    json.dump(res, open(out, "w"), indent=1)
    print(json.dumps(res), flush=True)

# ---------------------------------------------------------------- analysis
def stage_analyze(roots, fit, ctl_path, rdir):
    R = {(r["L"], r["N"]): r for r in (json.loads(l) for l in open(roots) if l.strip())}
    F = [json.loads(l) for l in open(fit) if l.strip()] if os.path.exists(fit) else []
    K = json.load(open(ctl_path))
    ctl, fail = {}, []
    ctl["C1"] = K["C1"]
    if K["C1"] > 1e-40: fail.append(f"C1 {K['C1']:.1e}")
    ctl["C2_rel"] = K["C2_rel"]; ctl["C2_at_gamma1"] = K["C2_at_gamma1"]
    if K["C2_rel"] > 1e-20 or K["C2_at_gamma1"] > 1e-20: fail.append("C2")
    c3 = [k for k, r in R.items() if "poly" in r and r["poly"]["n_on"] != r["n_c"]]
    ctl["C3_disagreements"] = len(c3)
    if c3: fail.append(f"C3 at {c3[:6]}")
    c4 = [k for k, r in R.items() if r["N"] > 64 and r["n_c_160"] != r["n_c"]]
    ctl["C4_disagreements"] = len(c4)
    if c4: fail.append(f"C4 at {c4[:6]}")
    ctl["C5_solver"] = K["C5_solver"]; ctl["C5_jac_rel"] = K["C5_jac_rel"]
    if K["C5_solver"] > 1e-8 or K["C5_jac_rel"] > 1e-5: fail.append("C5")
    missing = [(L, N) for L in LS for N in NS if (L, N) not in R]
    if missing: fail.append(f"missing {missing[:5]}")
    hr_pts = [(L, N) for L in (1.5, 1.75) for N in (192, 256)]
    HR = all(R[p]["on_circle"] for p in hr_pts if p in R) and not [p for p in hr_pts if p not in R]
    RR = any((p in R) and (not R[p]["on_circle"]) and R[p].get("n_c_160") == R[p]["n_c"] for p in hr_pts)
    oc = [(L, N) for (L, N), r in R.items() if N <= NFIT_MAX and r["on_circle"]]
    fd = {(f["L"], f["N"]): f for f in F}
    HF = len(oc) >= 3 and all(p in fd and fd[p]["solved"] for p in oc)
    RF = any(p in fd and fd[p]["failed"] for p in oc)
    vR = "inconclusive" if fail else ("positive" if HR else ("negative" if RR else "inconclusive"))
    vF = "inconclusive" if fail else ("positive" if HF else ("negative" if RF else "inconclusive"))
    verdict = f"R {vR}; F {vF}" + (f" (controls failed: {'; '.join(fail)})" if fail else "")
    json.dump({"controls": ctl, "fail": fail, "verdict": verdict, "HR": HR, "RR": RR, "HF": HF, "RF": RF,
               "on_circle_fit_points": oc}, open(os.path.join(rdir, "data", "analysis.json"), "w"), indent=1, default=str)
    Lx = ["# sampled_polya — results (2026-11-12)", "", f"VERDICT: {verdict}", "",
          "Controls: " + ", ".join(f"{k} {v:.1e}" if isinstance(v, float) else f"{k} {v}" for k, v in ctl.items())
          + (" (PASS)" if not fail else " (FAIL)"), "",
          f"HR {HR}, RR {RR} (points {hr_pts}); HF {HF}, RF {RF} (on-circle points with N ≤ {NFIT_MAX}: {len(oc)}).", "",
          "## Roots on the circle: n_c/N (✓ = all on the circle); `nec` = the necessary conditions a_k ≤ C(N, k)", "",
          "| L \\ N | " + " | ".join(str(N) for N in NS) + " |", "|---|" + "---|" * len(NS)]
    for L in LS:
        cells = []
        for N in NS:
            r = R.get((L, N))
            if r is None: cells.append("—"); continue
            s = "✓" if r["on_circle"] else f"{r['n_c']}/{N}"
            cells.append(s + ("" if r["necessary"] else " ¬nec"))
        Lx.append(f"| {L} | " + " | ".join(cells) + " |")
    Lx += ["", "## E (relative sup error of W against Ξ/Ξ(0) on |t| ≤ 10)", "",
           "| L \\ N | " + " | ".join(str(N) for N in NS) + " |", "|---|" + "---|" * len(NS)]
    for L in LS:
        Lx.append(f"| {L} | " + " | ".join(f"{R[(L, N)]['E']:.2g}" if (L, N) in R else "—" for N in NS) + " |")
    Lx += ["", "## Zero error (max over γ₁ … γ₅ below π/σ of the distance to the nearest real zero of W; — if none compared)", "",
           "| L \\ N | " + " | ".join(str(N) for N in NS) + " |", "|---|" + "---|" * len(NS)]
    for L in LS:
        Lx.append(f"| {L} | " + " | ".join((f"{R[(L, N)]['zero_err']:.2g}" if R[(L, N)]['zero_err'] is not None else "—")
                                         if (L, N) in R else "—" for N in NS) + " |")
    Lx += ["", "## Off-circle roots found by polyroots (N ≤ 64): count, largest |log|z||, their angles", "",
           "| L | N | n on (polyroots) | n_c (sign changes) | off | max |log|z|| | angles of off roots (rad) | how |", "|---|---|---|---|---|---|---|---|"]
    for L in LS:
        for N in NS:
            r = R.get((L, N))
            if r is None or "poly" not in r or not r["poly"]["off"]: continue
            off = r["poly"]["off"]
            Lx.append(f"| {L} | {N} | {r['poly']['n_on']} | {r['n_c']} | {2 * len(off)} | {max(o['log_abs_z'] for o in off):.3g} | "
                      f"{', '.join(f'{o['angle']:.3f}' for o in off[:6])} | {r['poly']['how']} |")
    Lx += ["", "## The inverse fit (on-circle Q with N ≤ 14)", "",
           "| L | N | σ | residual | solved | angle err | J_min > 0 | #J = 0 | J_max | E |", "|---|---|---|---|---|---|---|---|---|---|"]
    for f in sorted(F, key=lambda f: (f["L"], f["N"])):
        Lx.append(f"| {f['L']} | {f['N']} | {f['sigma']:.4f} | {f['residual']:.2e} | {f['solved']} | {f['angle_err']:.2e} | "
                  f"{f['J_min_pos']:.2e} | {f['J_zero']} | {f['J_max']:.3f} | {R[(f['L'], f['N'])]['E']:.3g} |")
    open(os.path.join(rdir, "RESULTS.md"), "w").write("\n".join(Lx) + "\n")
    print(f"VERDICT: {verdict}", flush=True)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "roots": stage_roots(sys.argv[2])
    elif cmd == "fit": stage_fit(sys.argv[2], sys.argv[3])
    elif cmd == "controls": stage_controls(sys.argv[2])
    elif cmd == "analyze": stage_analyze(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5])
