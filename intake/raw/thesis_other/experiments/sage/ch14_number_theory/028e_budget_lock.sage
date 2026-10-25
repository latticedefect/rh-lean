#!/usr/bin/env sage
# =============================================================================
# 028e_budget_lock.sage — does the photon balance lock at (3/4, 1/4)?
#
# 028d found the softest windowed mode's budget migrating: prime share of the
# boundary 26% → 75%, archimedean share 72% → 25%, passing through exactly
# (0.750, 0.250) at the framework window λ² = 169. If the split CONVERGES to
# (1 − 1/σ₁, 1/σ₁) = (3/4, 1/4), the photon's Weil conservation carries the
# Bekenstein coefficient 1/σ₁ = 1/4 — the framework's entropy fraction — and
# the protection mechanism is carrying a framework invariant. Test: extend
# the sweep to λ² = 2500 with K = 8 and report the shares + the residuals
# from (3/4, 1/4).
# =============================================================================

import numpy as np
from numpy.linalg import eigh

print("=" * 76, flush=True)
print(" 028e  THE BUDGET LOCK — photon balance shares vs (3/4, 1/4)")
print("=" * 76, flush=True)

EULER_GAMMA = float(euler_gamma)
XMIN, XMAX, DX = -40.0, 8.2, 0.001
x = np.arange(XMIN, XMAX + DX / 2, DX)
NX = len(x)

def mellin_at(grid, F, z):
    return np.trapezoid(F * np.exp(np.clip(z * grid, -700, 60)), grid)

def W_arch_classical(grid, F):
    Fi = lambda xx: np.interp(xx, grid, F, left=0.0, right=0.0)
    F1 = float(Fi(0.0))
    XC = 0.08
    xs = grid[grid > XC]
    num = Fi(xs) + np.exp(-xs) * Fi(-xs) - 2.0 * np.exp(-xs) * F1
    tail = np.trapezoid(num / (1.0 - np.exp(-2.0 * xs)), xs)
    def gval(xx):
        return ((Fi(xx) + np.exp(-xx) * Fi(-xx) - 2.0 * np.exp(-xx) * F1)
                / (1.0 - np.exp(-2.0 * xx)))
    g1, g2 = gval(XC / 2), gval(XC)
    sliver = XC * (1.5 * g1 - 0.5 * g2 + g2) / 2
    return (np.log(4 * np.pi) + EULER_GAMMA) * F1 + tail + sliver

_XPP, _LAMW = [], []
for p in prime_range(2, 6000):
    lp = float(np.log(p))
    m = 1
    while m * lp <= 8.7:
        _XPP.append(m * lp); _LAMW.append(lp)
        m += 1
_XPP = np.array(_XPP); _LAMW = np.array(_LAMW)
_ord = np.argsort(_XPP)
_XPP, _LAMW = _XPP[_ord], _LAMW[_ord]

def prime_side_zeta(grid, F):
    nz = np.where(np.abs(F) > 1e-18)[0]
    if not len(nz):
        return 0.0
    xmx = float(grid[nz[-1]])
    k = np.searchsorted(_XPP, xmx, side='right')
    if k == 0:
        return 0.0
    xs = _XPP[:k]
    Fp = np.interp(xs, grid, F, left=0.0, right=0.0)
    Fm = np.interp(-xs, grid, F, left=0.0, right=0.0)
    return float(np.sum(_LAMW[:k] * (Fp + np.exp(-xs) * Fm)))

def bump(t):
    out = np.zeros_like(t)
    sel = np.abs(t) < 1.0
    out[sel] = np.exp(1.0 - 1.0 / (1.0 - t[sel] ** 2))
    return out

def conv_pair(FA, FB):
    n = int(2 ** int(np.ceil(np.log2(2 * NX))))
    fa = np.fft.rfft(FA, n); fb = np.fft.rfft(FB, n)
    cc = np.fft.irfft(fa * fb, n)[:2 * NX - 1] * DX
    t = 2 * XMIN + DX * np.arange(2 * NX - 1)
    return t, cc

def star_grid(F):
    Frev = np.interp(-x, x, F, left=0.0, right=0.0)
    return np.exp(-x) * Frev

print("\n    λ²      boundary     primes      arch       p/b      a/b     "
      "dev(3/4)  dev(1/4)   min(Q)")
K = 8
for lam2 in [64, 169, 400, 900, 1600, 2500, 3600]:
    ell = float(np.log(np.sqrt(float(lam2))))
    if 2 * ell > XMAX - 0.3:
        print(f"    {lam2:5d}  (window exceeds grid reach, skipped)")
        continue
    fam = [bump(x / ell)]
    for k in range(1, K + 1):
        fam.append(bump(x / ell) * np.cos(k * np.pi * x / ell))
        fam.append(bump(x / ell) * np.sin(k * np.pi * x / ell))
    n = len(fam)
    stars = [star_grid(F) for F in fam]
    Bm = np.zeros((n, n)); Pm = np.zeros((n, n)); Am = np.zeros((n, n))
    for i in range(n):
        for j in range(i, n):
            t, Fc = conv_pair(stars[i], fam[j])
            Bm[i, j] = Bm[j, i] = np.real(mellin_at(t, Fc, 0.0)
                                          + mellin_at(t, Fc, 1.0))
            Pm[i, j] = Pm[j, i] = prime_side_zeta(t, Fc)
            Am[i, j] = Am[j, i] = W_arch_classical(t, Fc)
    Q = Bm - Pm - Am
    ev, V = eigh(Q)
    v0 = V[:, 0]
    b_, p_, a_ = float(v0 @ Bm @ v0), float(v0 @ Pm @ v0), float(v0 @ Am @ v0)
    pb, ab = p_ / b_, a_ / b_
    print(f"    {lam2:5d}  {b_:+10.5f} {p_:+10.5f} {a_:+10.5f}  "
          f"{pb:7.4f}  {ab:7.4f}  {pb-0.75:+8.4f}  {ab-0.25:+8.4f}  "
          f"{ev[0]:+9.6f}", flush=True)

print("\n" + "=" * 76)
print(" LOCK TEST: do (p/b, a/b) → (3/4, 1/4) = (1 − 1/σ₁, 1/σ₁)?")
print("=" * 76, flush=True)
