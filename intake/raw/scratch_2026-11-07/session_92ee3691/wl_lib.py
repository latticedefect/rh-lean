"""weil_levinson (sage -python).  Usage: sage -python weil_levinson.py <out_dir>
Weil's form on lag-delta translates of a cubic B-spline is Toeplitz; Levinson gives positivity (E_k > 0) and the entropy rate log E_k."""
import sys, json, math
import numpy as np
from scipy.special import psi
from math import comb, factorial

OUT = None
LMAX = math.log(55.0)
FLOOR = 1e-12


def Bspl(q, x):
    x = np.asarray(x, float); s = np.zeros_like(x)
    for j in range(q + 1):
        s += (-1) ** j * comb(q, j) * np.maximum(x + q / 2 - j, 0.0) ** (q - 1)
    return s / factorial(q - 1)


def vm_table(nmax):
    L = np.zeros(nmax + 1)
    for p in range(2, nmax + 1):
        if all(p % d for d in range(2, int(p ** 0.5) + 1)):
            q = p
            while q <= nmax:
                L[q] = math.log(p); q *= p
    return L


def arch_col(delta, M):
    xt, wt = np.polynomial.legendre.leggauss(24)
    edges = np.arange(0.0, 4000.0, 0.5)
    tau = (edges[:, None] + (xt[None, :] + 1) / 4).ravel(); w = np.tile(wt / 4, len(edges))
    k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
    s = np.sinc(delta * tau / (2 * math.pi))  # numpy sinc(x) = sin(pi x)/(pi x)
    base = w * delta ** 2 * s ** 8 * k / math.pi
    return np.array([np.sum(base * np.cos(m * delta * tau)) for m in range(M)])


def toeplitz_col(delta, M, weight):
    m = np.arange(M)
    c = delta * (math.sinh(delta / 4) / (delta / 4)) ** 4
    col = arch_col(delta, M) + 2 * c ** 2 * np.cosh(m * delta / 2)
    nmax = int(math.exp((M + 4) * delta)) + 2
    Lam = vm_table(nmax)
    for n in range(2, nmax + 1):
        if Lam[n] == 0 or weight(n) == 0: continue
        a = weight(n) * Lam[n] / math.sqrt(n) * delta
        ln = math.log(n) / delta
        col -= a * (Bspl(8, m - ln) + Bspl(8, m + ln))
    return col


def levinson(t):
    N = len(t); E = [t[0]]; g = []; a = np.zeros(0)
    for k in range(1, N):
        acc = t[k] + (a @ t[k - 1:0:-1] if k > 1 else 0.0)
        gk = -acc / E[-1]
        a = np.concatenate([a + gk * a[::-1], [gk]])
        g.append(gk); E.append(E[-1] * (1 - gk * gk))
        if E[-1] <= 0: break
    return np.array(E), np.array(g)


def is_pow_of(n, ps):
    for p in ps:
        while n % p == 0: n //= p
    return n == 1


fams = {"Z": lambda n: 1.0, "C1": lambda n: 1.01, "C2": lambda n: 1.0 if is_pow_of(n, (2, 3)) else 0.0, "C3": lambda n: 0.99}
res = {}
