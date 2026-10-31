"""edge_scan (registered: compute/receipts/2026-10-30_edge_scan/proposal.md).
zeta's window form W_lam = A + lam*B (prime weights scaled by lam): positivity interval around lam = 1 at one level.
Usage: sage -python edge_scan.py <a> <J> <out.json>"""
import sys, json, math, time
import numpy as np
from scipy.special import psi, eval_jacobi
from scipy.linalg import eigh
A_, J, OUT = float(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
T = 300.0; t0 = time.time()
X = math.exp(2 * A_); NMAX = int(math.floor(X))
def vm(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return math.log(p) if m == 1 else 0.0
    return 0.0
xw, ww = np.polynomial.legendre.leggauss(2400); w = (xw + 1) / 2 * A_; wts_w = ww / 2 * A_
xt, wt = np.polynomial.legendre.leggauss(60)
tau = np.concatenate([u + (xt + 1) / 2 for u in range(int(T))]); wts_t = np.tile(wt / 2, int(T))
u = w / A_
Phi = np.array([(1 - u ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, u) for j in range(J)])
Phi = Phi / np.sqrt(2 * (Phi ** 2) @ wts_w)[:, None]
Gram = 2 * (Phi * wts_w) @ Phi.T
Ghat = 2 * (Phi * wts_w) @ np.cos(np.outer(w, tau))
k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
prime = np.zeros_like(tau); used = []
for n in range(2, NMAX + 1):
    if n < X:
        L = vm(n)
        if L: prime += L / math.sqrt(n) * np.cos(tau * math.log(n)); used.append(n)
M0 = 2 * (Phi * wts_w) @ np.cosh(w / 2)
A = (Ghat * (wts_t * k)) @ Ghat.T / math.pi + 2 * np.outer(M0, M0)
B = (Ghat * (wts_t * (-2 * prime))) @ Ghat.T / math.pi
def lmin(lam): return eigh(A + lam * B, Gram, eigvals_only=True, subset_by_index=[0, 0])[0]
FLOOR = -1e-10
grid = np.round(np.arange(0, 2.0001, 0.001), 6); vals = np.array([lmin(l) for l in grid])
pos = vals >= FLOOR
def bis(l, r):
    fl = lmin(l) >= FLOOR
    for _ in range(40):
        mid = (l + r) / 2
        if (lmin(mid) >= FLOOR) == fl: l = mid
        else: r = mid
    return (l + r) / 2
i1 = int(np.argmin(np.abs(grid - 1.0)))
res = {'a': A_, 'x': X, 'J': J, 'prime_powers': used, 'lmin_at_1': float(lmin(1.0)),
       'dlmin_dlam_at_1': float((lmin(1 + 1e-6) - lmin(1 - 1e-6)) / 2e-6), 'grid_min': float(vals.min())}
if pos[i1]:
    lo = i1
    while lo > 0 and pos[lo - 1]: lo -= 1
    hi = i1
    while hi < len(grid) - 1 and pos[hi + 1]: hi += 1
    res['lam_minus'] = None if lo == 0 else bis(grid[lo - 1], grid[lo])
    res['lam_plus'] = None if hi == len(grid) - 1 else bis(grid[hi], grid[hi + 1])
else:
    # lam = 1 itself below the floor on the grid: locate the nearest positive points
    res['lam_minus'] = res['lam_plus'] = None
    res['note'] = 'lambda = 1 below the floor on the 0.001 grid'
    # refine near 1
    for l in (1 - 1e-6, 1 + 1e-6): res['lmin_%g' % l] = float(lmin(l))
res['positive_on_grid'] = int(pos.sum()); res['secs'] = round(time.time() - t0, 1)
json.dump(res, open(OUT, 'w'), indent=1)
print(A_, 'x=%.2f' % X, 'lmin(1)=%.3e' % res['lmin_at_1'], 'edges', res.get('lam_minus'), res.get('lam_plus'), res['secs'], 's', flush=True)
