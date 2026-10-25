"""
286_inverse_leeyang_zeta_zeros.sage (2026-09-03) — inverse Lee-Yang problem: for N = 2n sites find J >= 0 symmetric
with isingZ(N, J, beta=1, z) proportional to P_n(z) = prod_{j<=n} (z^2 - 2cos(s gamma_j) z + 1) at the 285 best scale;
bounded least squares on log-coefficients; report residual, J statistics, and the realized zeros vs targets.
Usage: sage -python 286_inverse_leeyang_zeta_zeros.sage [NMAX_PAIRS]
"""
import json, os, sys, time
import numpy as np
from mpmath import mp, zetazero, polyroots, mpf, cos as mcos, pi as mpi
from scipy.optimize import least_squares
mp.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "286_inverse_leeyang_zeta_zeros")
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
t0 = time.time()
rng = np.random.default_rng(285)
GAMMA = [float(zetazero(k).imag) for k in range(1, NMAX + 1)]
best285 = {int(r["n"]): r for r in map(json.loads, open(os.path.join(HERE, "_out", "285_zeta_zero_polynomial_coefficients.jsonl")))}
open(OUT + ".jsonl", "w").close()


def best_scale(n):
    """285's scan inline (needed for n outside 285's table): maximize min/max coefficient over s with s*gamma_n <= pi."""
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
    bits = np.stack([((idx >> i) & 1) for i in range(N)], axis=1).astype(np.float64)  # (2^N, N)
    size = bits.sum(axis=1).astype(np.int64)
    return bits, size


def ising_coeffs(J, bits, size, N):
    """c_m = sum_{|S|=m} exp(-2 * cut_J(S)), cut_J(S) = sum_{i in S, j notin S} J_ij (beta = 1)."""
    d = J.sum(axis=1)
    # cut(S) = sum_{i in S} d_i - sum_{i,j in S} J_ij
    lin = bits @ d
    quad = np.einsum("si,ij,sj->s", bits, J, bits)
    w = np.exp(-2.0 * (lin - quad))
    return np.bincount(size, weights=w, minlength=N + 1)


def unpack(x, N):
    J = np.zeros((N, N))
    iu = np.triu_indices(N, 1)
    J[iu] = x
    J = J + J.T
    return J


rows = []
for n in range(2, NMAX + 1):
    N = 2 * n
    s, ct = target_coeffs(n)
    lt = np.log(ct)
    bits, size = subset_tables(N)
    iu = np.triu_indices(N, 1)
    nvar = len(iu[0])

    def resid(x):
        c = ising_coeffs(unpack(x, N), bits, size, N)
        lc = np.log(c) - np.log(c.max())
        return lc - lt

    best = None
    starts = [np.full(nvar, 0.05), np.full(nvar, 0.2)] + [rng.uniform(0.0, 0.5, nvar) for _ in range(6)]
    for k, x0 in enumerate(starts):
        if time.time() - t0 > 2400:
            break
        sol = least_squares(resid, x0, bounds=(0.0, 10.0), max_nfev=4000, xtol=1e-14, ftol=1e-14, gtol=1e-12)
        r = float(np.max(np.abs(sol.fun)))
        if best is None or r < best[0]:
            best = (r, sol.x.copy(), k)
    if best is None:
        print(f'n={n}: budget exhausted before any start finished', flush=True); break
    r, x, k = best
    J = unpack(x, N)
    c = ising_coeffs(J, bits, size, N)
    with mp.workdps(40):
        rts = polyroots([mpf(float(v)) for v in reversed(list(c / c.max()))], maxsteps=400, extraprec=200)
        ang = sorted(set(round(float(abs(mp.arg(z))), 8) for z in rts if 1e-9 < float(abs(mp.arg(z))) < float(mpi) - 1e-9))
        offc = float(max(abs(abs(z) - 1) for z in rts))
    targets = [float(s * g) for g in GAMMA[:n]]
    ang_err = float(max(abs(a - b) for a, b in zip(ang[:n], targets))) if len(ang) >= n else None
    ev = np.sort(np.linalg.eigvalsh(J))
    row = dict(n=int(n), N=int(N), scale_s=float(s), residual_maxabs_logcoeff=r, start_index=int(k), off_circle=offc,
               realized_angles=[float(a) for a in ang[:n]], target_angles=targets, max_angle_error=ang_err,
               n_bonds_pos=int((J[iu] > 1e-6).sum()), n_bonds=int(nvar), J_min=float(J[iu].min()), J_max=float(J[iu].max()),
               degree_seq=[float(v) for v in np.sort(J.sum(axis=1))], J_spectrum=[float(v) for v in ev],
               elapsed_s=float(time.time() - t0))
    rows.append(row)
    with open(OUT + ".jsonl", "a") as fh:
        fh.write(json.dumps(row) + "\n")
    print(f"n={n} N={N:2d} s={s:.5f} resid={r:.2e} off_circle={offc:.1e} angle_err={ang_err} bonds>0={row['n_bonds_pos']}/{nvar} "
          f"Jmax={row['J_max']:.3f}   {time.time()-t0:.0f}s", flush=True)
    print("   realized:", [round(a, 4) for a in ang[:n]], " target:", [round(a, 4) for a in targets], flush=True)
json.dump(dict(meta=dict(nmax_pairs=NMAX, beta=1.0, elapsed_s=float(time.time() - t0)), rows=rows), open(OUT + ".json", "w"), indent=1)
print(f"saved {OUT}.json ({time.time()-t0:.0f}s)")
