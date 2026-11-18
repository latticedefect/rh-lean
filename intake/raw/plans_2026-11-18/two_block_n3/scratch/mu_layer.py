"""mu_layer (quick test): complement bounds for the two-block test at level x (default 4), three ways.
For unit h orthogonal to the first N even Legendre modes on [-a, a], w = |h^(tau)|^2 dtau / (pi ||h||^2) on tau > 0 is a
probability measure with w([0, T)) <= eps_N(T) = (1/pi) int_0^T sum_{j>=N} |phi^_j|^2 (Cauchy-Schwarz), and the pole-free form
is A(h) = int K dw with K = Ex(tau) = k(tau) - sum_{m<x} 2 Lambda(m) m^{-1/2} cos(tau log m), k = Re psi(1/4 + i tau/2) - log pi.
  (a) one threshold, K >= k - C (level_three_block): max_T k(T) - C - (k(T) - k(0)) eps_N(T);
  (b) layer cake, K >= k - C: k(0) - C + int max(0, 1 - eps_N(T)) k'(T) dT;
  (c) layer cake, K >= Kt(T) = inf_{tau >= T} Ex(tau) (nondecreasing envelope): Kt(0) + int max(0, 1 - eps_N(T)) dKt(T).
(b), (c) use int K dw >= int Kt dw = Kt(0) + int w((T, inf)) dKt(T) >= Kt(0) + int max(0, 1 - eps_N(T)) dKt(T).
Grid quantities here are floats (quick test), not enclosures.
Usage: sage -python mu_layer.py [x] [N,N,...]
"""
import sys
import numpy as np
import mpmath as mp
from scipy.special import spherical_jn

x = int(sys.argv[1]) if len(sys.argv) > 1 else 4
NS = [int(t) for t in sys.argv[2].split(",")] if len(sys.argv) > 2 else [10, 12, 16, 20, 24, 30, 40, 50, 60]
a = float(mp.log(x) / 2)
def mangoldt(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return p if m == 1 else 0
    return 0
ms = [m for m in range(2, x) if mangoldt(m)]
wts = [2 * np.log(mangoldt(m)) / np.sqrt(m) for m in ms]
C = sum(wts)
mp.mp.dps = 20
H = 0.02
TBIG = 4000.0
grid = np.arange(0, TBIG + H / 2, H)
kv = np.array([float(mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * mp.mpf(t) / 2)) - mp.log(mp.pi)) for t in grid[::10]])
# k on the fine grid by interpolation of the coarse one (k is smooth, monotone): quick test only
kf = np.interp(grid, grid[::10], kv)
Ex = kf - sum(w * np.cos(grid * np.log(m)) for w, m in zip(wts, ms))
Kt = np.minimum.accumulate(Ex[::-1])[::-1]      # inf over tau >= T on the grid up to TBIG
Kt = np.minimum(Kt, kf[-1] - C)
k0 = kf[0]
xs, ws = np.polynomial.legendre.leggauss(6)
def tN(N, tau):
    z = a * tau
    jmax = max(N, int((z + 80) / 2) + 1)
    js = np.arange(N, jmax + 1)
    return float(np.sum(2 * a * (4 * js + 1) * spherical_jn(2 * js, z) ** 2))
print(f"x = {x}, a = {a:.6f}, primes {ms}, C = {C:.6f}, k(0) = {k0:.6f}, min Ex on grid = {Ex.min():.4f} at {grid[Ex.argmin()]:.2f}")
print("| N | (a) one threshold (T) | (b) layer cake, k - C | (c) layer cake, Ex envelope | T where eps = 1 |")
for N in NS:
    eps = [0.0]; acc = 0.0; i = 0
    while acc < 1.0 and i < len(grid) - 1:
        t0, t1 = grid[i], grid[i + 1]
        acc += sum(wq * tN(N, (t0 + t1) / 2 + (t1 - t0) / 2 * xq) for xq, wq in zip(xs, ws)) * (t1 - t0) / 2 / np.pi
        eps.append(acc); i += 1
    eps = np.array(eps); n = len(eps)
    one = max((kf[j] - C - (kf[j] - k0) * eps[j], grid[j]) for j in range(n))
    b = k0 - C + np.sum(np.maximum(0, 1 - eps[1:]) * np.diff(kf[:n]))
    c = Kt[0] + np.sum(np.maximum(0, 1 - eps[1:]) * np.diff(Kt[:n]))
    print(f"| {N} | {one[0]:.4f} ({one[1]:.1f}) | {b:.4f} | {c:.4f} | {grid[n - 1]:.1f} |", flush=True)
