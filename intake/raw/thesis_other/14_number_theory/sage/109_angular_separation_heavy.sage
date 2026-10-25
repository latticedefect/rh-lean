"""
109_angular_separation_heavy.sage
Heavy test: angular separation at q -> 1, primes to 5000.
Parallelizes the theta sweep WITHIN each prime using numpy vectorization
(which releases GIL and uses BLAS threads). Fast per-prime, serial across primes.

OUTPUT: data only.
"""

from sage.all import *
import numpy as np
import sys

THETA_PTS = 2000
Q_VALUES = [1.01, 1.05, 1.1, 1.5, 2.0]
PRIME_MAX = 5000

# Precompute theta grid
thetas = np.linspace(0.005, np.pi - 0.005, THETA_PTS)
u_grid = {q: np.exp(-1j * thetas) / np.sqrt(q) for q in Q_VALUES}

def find_min_angles(evs, q_val):
    """Vectorized: compute log|det| at all thetas simultaneously."""
    u = u_grid[q_val]
    evs_interp = np.array([1.0 + (e - 1.0) * (q_val - 1.0) for e in evs])

    # Shape: (n_eigenvalues, n_thetas)
    # P_j(theta) = 1 - lambda_j * u + q * u^2
    lam_col = evs_interp[:, np.newaxis]  # (n_ev, 1)
    u_row = u[np.newaxis, :]             # (1, n_theta)

    P = 1.0 - lam_col * u_row + q_val * u_row * u_row  # (n_ev, n_theta)
    log_det = np.sum(np.log(np.abs(P)), axis=0)          # (n_theta,)

    idx = np.argmin(log_det)
    return thetas[idx], log_det[idx]

print("=" * 72)
print(f" ANGULAR SEPARATION — VECTORIZED, PRIMES TO {PRIME_MAX}")
print("=" * 72)

by_q = {q: [] for q in Q_VALUES}
n_done = 0

test_primes = [p for p in primes(11, PRIME_MAX)]
print(f"  {len(test_primes)} primes queued")
sys.stdout.flush()

for p in test_primes:
    try:
        BM = BrandtModule(p)
        nn = BM.dimension()
        if nn < 3:
            continue

        B2 = BM.hecke_matrix(2)
        B2_np = np.array(matrix(ZZ, nn, nn, lambda i,j: B2[i,j]), dtype=float)
        evs = sorted(np.linalg.eigvalsh(B2_np).tolist(), reverse=True)

        for q_val in Q_VALUES:
            theta_min, logdet_min = find_min_angles(evs, q_val)
            by_q[q_val].append((int(p), nn, theta_min, logdet_min))

        n_done += 1
        if n_done % 100 == 0:
            print(f"  ... {n_done} primes done (p = {int(p)})")
            sys.stdout.flush()

    except Exception:
        pass

print(f"  {n_done} primes completed")

# Report
for q_val in Q_VALUES:
    data = by_q[q_val]
    if not data:
        continue

    gap = (np.sqrt(q_val) - 1)**2
    th = np.array([d[2] for d in data])
    mean_t = np.mean(th) / np.pi
    std_t = np.std(th) / np.pi
    near_pi3 = int(np.sum(np.abs(th - np.pi/3) < 0.1))
    pct = 100.0 * near_pi3 / len(th)

    print(f"\n{'='*72}")
    print(f"  q = {q_val}, gap = {gap:.6f}, n = {len(data)}")
    print(f"  mean theta/pi = {mean_t:.6f}, std = {std_t:.6f}")
    print(f"  near pi/3 = {near_pi3}/{len(data)} = {pct:.1f}%")

    bins_e = np.linspace(0, np.pi, 13)
    hist, _ = np.histogram(th, bins=bins_e)
    for i in range(len(hist)):
        if hist[i] > 0:
            lo = bins_e[i] / np.pi
            hi = bins_e[i+1] / np.pi
            bar = "#" * min(hist[i], 80)
            m = " <-- pi/3" if lo <= 1.0/3 < hi else ""
            print(f"    [{lo:.2f},{hi:.2f})pi: {hist[i]:>4d} {bar}{m}")

    for h_lo, h_hi in [(2,10),(10,30),(30,60),(60,100),(100,200),(200,500)]:
        bt = th[np.array([h_lo <= d[1] < h_hi for d in data])]
        if len(bt) > 0:
            print(f"    H[{h_lo:>3d},{h_hi:>3d}): n={len(bt):>4d} mean={np.mean(bt)/np.pi:.6f} std={np.std(bt)/np.pi:.6f}")

print(f"\n{'='*72}")
print(f"  SUMMARY")
print(f"  {'q':>6s} {'gap':>10s} {'mean/pi':>10s} {'std/pi':>10s} {'near':>8s}")
for q_val in Q_VALUES:
    data = by_q[q_val]
    if data:
        th = np.array([d[2] for d in data])
        gap = (np.sqrt(q_val) - 1)**2
        m = np.mean(th) / np.pi
        s = np.std(th) / np.pi
        n3 = int(np.sum(np.abs(th - np.pi/3) < 0.1))
        print(f"  {q_val:>6.2f} {gap:>10.6f} {m:>10.6f} {s:>10.6f} {n3:>4d}/{len(data)}")
print(f"  pi/3 = 0.333333")
print(f"  total = {n_done}")
