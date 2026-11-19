"""comb_norm (quick test, not a receipt): the prime comb as an operator on the window's interval.

For a function g on [-L/2, L/2], L = log x, the comb is sum_{2<=n<=x} w_n A_g(log n), w_n = Lambda(n) n^(-1/2),
A_g(t) = int g(u) g(u + t) du; it is the quadratic form <g, C_x g> of C_x = sum_n w_n (S_{log n} + S_{-log n})/2 compressed to
the interval (S_a the shift).  So `comb(g) <= lam(x) ||g||^2`, lam(x) = top eigenvalue of C_x, for every window, against the
far floor's `|A_g(log n)| <= ||g||^2` (`comb <= S(x) ||g||^2`, S = sum w_n).  Modulated windows phi(u) cos(tau* u) at a
Kronecker point tau* reach lam(x) with arch part ~ k(tau*), so k(T) > 2 lam(x) is what a far bound through the comb's norm
needs, against k(T) > 2 S(x) (the thesis) and the pointwise inf of m_x (far_need.py).
Discretised on step functions of width d (Rayleigh quotients of step functions are exact, so lam_d <= lam and lam_d -> lam):
C is Toeplitz with entries sum_n w_n [tri(m d + a_n) + tri(m d - a_n)] / (2 d), tri(s) = max(0, d - |s|).
Floats.  Usage (repo root): sage -python intake/raw/plans_2026-11-18/band_level_four/scratch/comb_norm.py
"""
import math
import numpy as np
from scipy.linalg import toeplitz, eigh
from scipy.special import psi
from scipy.optimize import brentq


def vm(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0:
                m //= p
            return math.log(p) if m == 1 else 0.0
    return 0.0


def lam(x, M):
    L = math.log(x)
    d = L / M
    ns = [n for n in range(2, int(math.floor(x)) + 1) if vm(n) > 0]
    a = np.array([math.log(n) for n in ns])
    w = np.array([vm(n) / math.sqrt(n) for n in ns])
    s = np.arange(M) * d
    tri = lambda t: np.maximum(0.0, d - np.abs(t))
    col = (w[None, :] * (tri(s[:, None] + a[None, :]) + tri(s[:, None] - a[None, :]))).sum(axis=1) / (2 * d)
    ev, V = eigh(toeplitz(col))
    return ev[-1], ev[-2], V[:, -1], w.sum()


def k(t):
    return psi(0.25 + 0.5j * t).real - math.log(math.pi)


def k_inv(v):
    if v > 20:  # k(T) = log(T/2pi) + O(1/T^2) there
        return 2 * math.pi * math.exp(v)
    return brentq(lambda t: k(t) - v, 1e-6, 1e12)


if __name__ == "__main__":
    print("| x | S(x) | lam(x), M = 800 | lam, M = 1600 | lam/S | 2nd eig | T: k(T) = 2 lam | T: k(T) = 2 S |")
    for x in (3.5, 4, 5, 6, 7, 8, 10, 12, 16, 20, 30, 50, 100, 200, 500, 1000, 3000, 10000):
        l1, _, _, S = lam(x, 800)
        l2, e2, v, _ = lam(x, 1600)
        print(f"| {x} | {S:.4f} | {l1:.4f} | {l2:.4f} | {l2 / S:.3f} | {e2:.4f} | {k_inv(2 * l2):.4g} | {k_inv(2 * S):.4g} |",
              flush=True)
    # the top eigenvector's shape at x = 100 (where on the interval the extremal function sits)
    l2, e2, v, S = lam(100, 1600)
    v = v * np.sign(v[np.argmax(np.abs(v))])
    q = np.abs(v) ** 2 / np.sum(np.abs(v) ** 2)
    edges = np.linspace(0, 1600, 11).astype(int)
    print("x = 100, top eigenvector: mass by tenth of the interval:", " ".join(f"{q[edges[i]:edges[i+1]].sum():.3f}" for i in range(10)))
