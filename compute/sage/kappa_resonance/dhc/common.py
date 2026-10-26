"""common.py -- the functions of the DH / Epstein off-line-zero controls (evaluation, coefficients, Lambda, archimedean data)."""
import math
import mpmath as mp

mp.mp.dps = 30
KAP = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)
A5 = [0, 1, KAP, -KAP, -1]

# ---------------------------------------------------------------- evaluation (mpmath)
def f_DH(s):
    s = mp.mpmathify(s)
    return mp.mpf(5) ** (-s) * sum(A5[r] * mp.zeta(s, mp.mpf(r) / 5) for r in range(1, 5))

def Lam_DH_direct(s):                    # completed, right half-plane (any s works through Hurwitz)
    s = mp.mpmathify(s)
    return (mp.mpf(5) / mp.pi) ** (s / 2) * mp.gamma((s + 1) / 2) * f_DH(s)

CH4 = [0, 1, 0, -1]
CH5 = [0, 1, -1, -1, 1]
CH20 = [CH4[n % 4] * CH5[n % 5] for n in range(20)]

def F_B(s, c):
    s = mp.mpmathify(s)
    w1 = (1 + mp.mpf(c)) / 2; w2 = (1 - mp.mpf(c)) / 2
    zk = mp.zeta(s) * mp.dirichlet(s, CH20)
    l2 = mp.dirichlet(s, CH4) * mp.dirichlet(s, CH5)
    return w1 * zk + w2 * l2

def Lam_B_direct(s, c):
    s = mp.mpmathify(s)
    return (mp.sqrt(20) / (2 * mp.pi)) ** s * mp.gamma(s) * F_B(s, c)

def sym(Lam_direct):
    """Lambda(s) = Lambda(1-s): evaluate in the right half-plane only."""
    def L(s):
        s = mp.mpmathify(s)
        if s.real < 0.5:
            s = 1 - s
        return Lam_direct(s)
    return L

Lam_DH = sym(Lam_DH_direct)
def Lam_Bc(c): return sym(lambda s: Lam_B_direct(s, c))

# ---------------------------------------------------------------- Dirichlet coefficients
def coef_DH(n): return A5[n % 5]

def _divs(n):
    return [d for d in range(1, n + 1) if n % d == 0]

def coef_B(n, c):
    w1 = (1 + mp.mpf(c)) / 2; w2 = (1 - mp.mpf(c)) / 2
    ak = sum(CH20[d % 20] for d in _divs(n))
    b = sum(CH4[d % 4] * CH5[(n // d) % 5] for d in _divs(n))
    return w1 * ak + w2 * b

def coef_L2(n): return coef_B(n, -1)
def coef_zk(n): return coef_B(n, 1)
def coef_chi4(n): return CH4[n % 4]

def lambda_from_coef(coef, nmax):
    """Lambda_f(n), n=1..nmax: formal -f'/f, f=sum coef(n)n^-s, coef(1)=1.  Returns list L[0..nmax] (mp)."""
    a = [mp.mpf(0)] + [mp.mpf(coef(n)) for n in range(1, nmax + 1)]
    assert a[1] == 1
    L = [mp.mpf(0)] * (nmax + 1)
    for n in range(2, nmax + 1):
        s = a[n] * mp.log(n)
        for d in range(2, n):
            if n % d == 0:
                s -= a[n // d] * L[d]
        L[n] = s
    return L

def sigma0(coef, nmax=200000, lo=1.0, hi=4.0):
    """smallest sigma with sum_{n>=2}|a(n)| n^-sigma < 1 (tail beyond nmax bounded by max|a| * integral) -- crude, double precision."""
    import numpy as np
    n = np.arange(2, nmax + 1, dtype=float)
    a = np.abs(np.array([float(coef(int(k))) for k in range(2, nmax + 1)]))
    amax = a.max()
    def S(sg):
        return float(np.sum(a * n ** (-sg))) + amax * nmax ** (1 - sg) / (sg - 1)
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if S(mid) < 1: hi = mid
        else: lo = mid
    return hi
