"""
287_zeta_ring_circulant.sage (2026-09-03) — the ring ansatz: N = 2n sites on a cycle, J_ij = j(dist(i,j)), unknowns
j(1..n) >= 0, coefficients of isingZ(N, J, 1, z) matched to P_n(z) = prod_{k<=n}(z^2 - 2cos(s gamma_k) z + 1) at 285's
scale; residual, uniqueness across starts, the profile j(d) and fits (Gaussian / exponential / power law).
Usage: sage -python 287_zeta_ring_circulant.sage [NMAX_PAIRS]
"""
import json, os, sys, time
import numpy as np
from mpmath import mp, zetazero, polyroots, mpf, pi as mpi
from scipy.optimize import least_squares
mp.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "287_zeta_ring_circulant")
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
t0 = time.time()
rng = np.random.default_rng(287)
GAMMA = [float(zetazero(k).imag) for k in range(1, NMAX + 1)]
best285 = {int(r["n"]): r for r in map(json.loads, open(os.path.join(HERE, "_out", "285_zeta_zero_polynomial_coefficients.jsonl")))}
open(OUT + ".jsonl", "w").close()


def best_scale(n):
    if n in best285:
        return best285[n]["best_s"]
    gam = GAMMA[:n]; smax = np.pi / gam[-1]; best = None
    for k in range(1, 201):
        s = smax * k / 200.0
        c = np.array([1.0])
        for g in gam:
            c = np.convolve(c, np.array([1.0, -2.0 * np.cos(s * g), 1.0]))
        ratio = c.min() / c.max()
        if best is None or ratio > best[1]:
            best = (s, ratio)
    return float(best[0])


def target_coeffs(n):
    s = best_scale(n)
    c = np.array([1.0])
    for g in GAMMA[:n]:
        c = np.convolve(c, np.array([1.0, -2.0 * np.cos(s * g), 1.0]))
    return s, c / c.max()


def subset_tables(N):
    idx = np.arange(1 << N, dtype=np.int64)
    bits = np.stack([((idx >> i) & 1) for i in range(N)], axis=1).astype(np.float64)
    return bits, bits.sum(axis=1).astype(np.int64)


def ring_matrix(jd, N):
    n = len(jd)
    J = np.zeros((N, N))
    for i in range(N):
        for k in range(N):
            if i != k:
                d = min(abs(i - k), N - abs(i - k))
                J[i, k] = jd[d - 1]
    return J


def ising_coeffs(J, bits, size, N):
    d = J.sum(axis=1)
    lin = bits @ d
    quad = np.einsum("si,ij,sj->s", bits, J, bits)
    w = np.exp(-2.0 * (lin - quad))
    return np.bincount(size, weights=w, minlength=N + 1)


rows = []
for n in range(2, NMAX + 1):
    N = 2 * n
    s, ct = target_coeffs(n)
    lt = np.log(ct)
    bits, size = subset_tables(N)

    def resid(x):
        c = ising_coeffs(ring_matrix(x, N), bits, size, N)
        return np.log(c) - np.log(c.max()) - lt

    sols = []
    starts = [np.full(n, 0.1), np.full(n, 0.3), np.linspace(0.5, 0.02, n)] + [rng.uniform(0.0, 0.6, n) for _ in range(9)]
    for x0 in starts:
        if time.time() - t0 > 1100:
            break
        sol = least_squares(resid, x0, bounds=(0.0, 10.0), max_nfev=6000, xtol=1e-15, ftol=1e-15, gtol=1e-13)
        sols.append((float(np.max(np.abs(sol.fun))), sol.x.copy()))
    sols.sort(key=lambda t: t[0])
    r, x = sols[0]
    good = [sx for (sr, sx) in sols if sr < 1e-8]
    spread = float(max(np.max(np.abs(g - good[0])) for g in good)) if len(good) > 1 else None
    J = ring_matrix(x, N)
    c = ising_coeffs(J, bits, size, N)
    with mp.workdps(40):
        rts = polyroots([mpf(float(v)) for v in reversed(list(c / c.max()))], maxsteps=400, extraprec=200)
        ang = sorted(set(round(float(abs(mp.arg(z))), 8) for z in rts if 1e-9 < float(abs(mp.arg(z))) < float(mpi) - 1e-9))
        offc = float(max(abs(abs(z) - 1) for z in rts))
    targets = [float(s * g) for g in GAMMA[:n]]
    ang_err = float(max(abs(a - b) for a, b in zip(ang[:n], targets))) if len(ang) >= n else None
    prof = x / x[0] if x[0] > 0 else x
    d = np.arange(1, n + 1, dtype=float)
    fits = {}
    if n >= 3 and np.all(prof > 0):
        lp = np.log(prof)
        A_g = np.vstack([np.ones(n), d ** 2]).T; cg = np.linalg.lstsq(A_g, lp, rcond=None)[0]; fits["gaussian_resid"] = float(np.max(np.abs(A_g @ cg - lp))); fits["gaussian_coeff"] = float(cg[1])
        A_e = np.vstack([np.ones(n), d]).T; ce = np.linalg.lstsq(A_e, lp, rcond=None)[0]; fits["exp_resid"] = float(np.max(np.abs(A_e @ ce - lp))); fits["exp_coeff"] = float(ce[1])
        A_p = np.vstack([np.ones(n), np.log(d)]).T; cp = np.linalg.lstsq(A_p, lp, rcond=None)[0]; fits["power_resid"] = float(np.max(np.abs(A_p @ cp - lp))); fits["power_exponent"] = float(cp[1])
    row = dict(n=int(n), N=int(N), scale_s=float(s), residual_maxabs_logcoeff=r, n_good_starts=int(len(good)), start_spread=spread,
               off_circle=offc, realized_angles=[float(a) for a in ang[:n]], target_angles=targets, max_angle_error=ang_err,
               j_profile=[float(v) for v in x], j_profile_normalized=[float(v) for v in prof], monotone_decreasing=bool(np.all(np.diff(x) <= 1e-9)),
               fits=fits, elapsed_s=float(time.time() - t0))
    rows.append(row)
    with open(OUT + ".jsonl", "a") as fh:
        fh.write(json.dumps(row) + "\n")
    print(f"n={n} N={N:2d} resid={r:.2e} good_starts={len(good)} spread={spread} off={offc:.1e} angle_err={ang_err} "
          f"mono={row['monotone_decreasing']}   {time.time()-t0:.0f}s", flush=True)
    print("   j(d)=", [round(v, 5) for v in x], " fits:", {k: round(v, 4) for k, v in fits.items()}, flush=True)
json.dump(dict(meta=dict(nmax_pairs=NMAX, beta=1.0, elapsed_s=float(time.time() - t0)), rows=rows), open(OUT + ".json", "w"), indent=1)
print(f"saved {OUT}.json ({time.time()-t0:.0f}s)")
