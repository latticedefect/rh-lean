"""local_norm (quick test, not a receipt): the comb's norm on windows sitting at one height.

A window at height tau is g = Re(phi(u) e^{i tau u}) with phi on [-L/2, L/2], L = log x.  Its comb is, up to terms that
oscillate at 2 tau, Re sum_n w_n e^{i tau log n} <phi, S_{log n} phi>, the form of the Hermitian operator
H(tau) = sum_n w_n (e^{i tau a_n} S_{a_n} + e^{-i tau a_n} S_{-a_n}) / 2, a_n = log n, compressed to the interval; its arch part
is about k(tau) ||g||^2.  So the far part at height tau is about F(x, tau) = k(tau) - 2 lam(x; tau), lam = top eigenvalue of
H(tau): what a far floor through the comb has to bound below.  lam(x; tau) <= lam(x) (comb_norm.py) and lam(x; 0) = lam(x).
Step functions of width d as in comb_norm.py.  Floats.
Usage (repo root): sage -python intake/raw/plans_2026-11-18/band_level_four/scratch/local_norm.py
"""
import math
import numpy as np
from scipy.special import psi


def vm(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0:
                m //= p
            return math.log(p) if m == 1 else 0.0
    return 0.0


def setup(x, M):
    L = math.log(x)
    d = L / M
    ns = [n for n in range(2, int(math.floor(x)) + 1) if vm(n) > 0]
    a = np.array([math.log(n) for n in ns])
    w = np.array([vm(n) / math.sqrt(n) for n in ns])
    D = (np.arange(M)[None, :] - np.arange(M)[:, None]) * d          # u_j - u_i
    tri = lambda t: np.maximum(0.0, d - np.abs(t)) / (2 * d)
    P = np.stack([wn * tri(D - an) for wn, an in zip(w, a)])        # S_{a} part, per tooth
    Q = np.stack([wn * tri(D + an) for wn, an in zip(w, a)])        # S_{-a} part
    return a, P, Q


def lam_at(a, P, Q, tau):
    e = np.exp(1j * tau * a)[:, None, None]
    H = (e * P + np.conj(e) * Q).sum(axis=0)
    return np.linalg.eigvalsh(H)[-1]


def k(t):
    return psi(0.25 + 0.5j * t).real - math.log(math.pi)


if __name__ == "__main__":
    M, h = 160, 0.05
    print("| x | lam(x) = lam(x; 0) | max lam(x; tau), tau in [10, 3000] | last tau with F < 0 | 2 pi x | min F on [2 pi x, 3000] | min F on [3000 - 500, 3000] |")
    import sys
    for x in ([float(v) for v in sys.argv[1:]] or (4, 8, 16, 32, 64, 128)):
        a, P, Q = setup(x, M)
        taus = np.arange(10.0, 3000.0, h)
        lams = np.array([lam_at(a, P, Q, t) for t in taus])
        F = k(taus) - 2 * lams
        neg = taus[F < 0]
        last = f"{neg.max():.1f}" if len(neg) else "none"
        sel = taus >= 2 * math.pi * x
        print(f"| {x} | {lam_at(a, P, Q, 0.0):.4f} | {lams.max():.4f} | {last} | {2 * math.pi * x:.1f} | "
              f"{F[sel].min():.4f} | {F[taus >= 2500].min():.4f} |", flush=True)
