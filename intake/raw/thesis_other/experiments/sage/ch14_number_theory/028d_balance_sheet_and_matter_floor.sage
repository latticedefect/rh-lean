#!/usr/bin/env sage
# =============================================================================
# 028d_balance_sheet_and_matter_floor.sage
#
# Two deciders after 028b/c:
#  (A) MATTER FLOOR: 028b found the Deligne sectors hold min ≈ 0.015-0.02 at
#      K=5 across all windows, while the photon line's c(K) → 0 with K.
#      Does the cuspidal floor survive K = 8, 12? A K-stable floor = a real
#      spectral gap of the matter sector (inequality protection with slack);
#      collapse = small-family artifact and the matter/photon contrast is
#      then about RATE, not floor.
#  (B) THE PHOTON BALANCE SHEET: on the softest windowed mode, decompose the
#      geometric side into (boundary | prime | archimedean) pieces per window.
#      The total rides ~λ^{-0.9}·10^{-3}; the pieces are O(1)+. As each prime
#      enters the window, WHO absorbs it? Vapor architecture predicts the
#      ARCHIMEDEAN term tracks the prime side (the throat's scaling density
#      compensates — the photon "lives in the vapor"); the alternative is
#      the pole/boundary. This localizes the protection mechanism.
#
# Engine: 028b conventions (oracle-validated; Satake power sums for cuspidal).
# =============================================================================

import numpy as np
from numpy.linalg import eigh
from scipy.special import digamma as scipy_digamma

print("=" * 76, flush=True)
print(" 028d  MATTER FLOOR (K-scan) + THE PHOTON BALANCE SHEET")
print("=" * 76, flush=True)

EULER_GAMMA = float(euler_gamma)
XMIN, XMAX, DX = -40.0, 8.0, 0.001
x = np.arange(XMIN, XMAX + DX / 2, DX)
NX = len(x)

def mellin_line(grid, F, dxv):
    G = F * np.exp(0.5 * grid)
    n = int(2 ** int(np.ceil(np.log2(2 * len(grid)))))
    spec = np.conj(np.fft.fft(G, n)) * dxv
    r = 2 * np.pi * np.fft.fftfreq(n, d=dxv)
    Fhat = spec * np.exp(1j * r * grid[0])
    idx = np.argsort(r)
    return r[idx], Fhat[idx]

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

_XPP, _NPP = [], []
for p in prime_range(2, 5000):
    lp = float(np.log(p))
    m = 1
    while m * lp <= 8.5:
        _XPP.append(m * lp); _NPP.append((int(p), int(m)))
        m += 1
_XPP = np.array(_XPP)
_ord = np.argsort(_XPP)
_XPP = _XPP[_ord]; _NPP = [_NPP[i] for i in _ord]
_LAM = np.array([np.log(p) for (p, m) in _NPP])

def prime_side(grid, F, A_func):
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
    Avals = np.array([A_func(p, m) for (p, m) in _NPP[:k]])
    return float(np.sum(_LAM[:k] * Avals * (Fp + np.exp(-xs) * Fm)))

SIGP = 3.0
probe_om = np.arange(0.0, 30.001, 1.0)
K_emp = np.array([W_arch_classical(x, np.exp(-x*x/(2*SIGP**2))*np.cos(om*x))
                  for om in probe_om])
K_psi = np.real(scipy_digamma(0.25 + 0.5j * probe_om)) - np.log(np.pi)
c_resid = K_emp + K_psi
def c_emp_at(rr):
    return np.interp(np.abs(rr), probe_om, c_resid,
                     left=float(c_resid[0]), right=float(c_resid[-1]))

def W_arch_spectral(grid, F, dxv, kernel_at):
    r, Fh = mellin_line(grid, F, dxv)
    sel = np.abs(r) < 400
    return np.real(np.trapezoid(Fh[sel] * kernel_at(r[sel]), r[sel])) / (2 * np.pi)

def cusp_kernel(rr):
    return (-(2.0 * np.real(scipy_digamma(1.0 + 1j * rr))
              - 2.0 * np.log(2 * np.pi) + np.log(167.0)) + c_emp_at(rr))

print("\n  building Brandt blocks (p ≤ 200)...", flush=True)
B = BrandtModule(167)
T2 = B.hecke_matrix(2)
xpoly = polygen(QQ, 'x')
Wa = (T2**2 + T2 - 1).right_kernel()
Qb = T2.charpoly() // ((xpoly - 3) * (xpoly**2 + xpoly - 1))
Wb = (Qb(T2)).right_kernel()
def sector_block(p, Wsec):
    Tp = B.hecke_matrix(p)
    rows = [Wsec.coordinate_vector(Tp * v) for v in Wsec.basis()]
    return matrix(QQ, rows).transpose()
BLOCKS = {p: (sector_block(p, Wa), sector_block(p, Wb))
          for p in prime_range(2, 200) if p != 167}

def cusp_A_factory(which):
    cache = {}
    def A(p, m):
        if p == 167:
            s = -1.0 if which == 'a' else 1.0
            return (s ** m) * (167.0 ** (-m / 2.0))
        if p not in BLOCKS:
            return 0.0
        M1 = BLOCKS[p][0] if which == 'a' else BLOCKS[p][1]
        dim = M1.nrows()
        key = (p, m)
        if key in cache:
            return cache[key]
        S_prev = 2 * identity_matrix(QQ, dim)
        S_cur = M1
        for _ in range(m - 1):
            S_prev, S_cur = S_cur, M1 * S_cur - p * S_prev
        val = float(S_cur.trace()) / float(p ** (m / 2.0)) / dim
        cache[key] = val
        return val
    return A

A_a, A_b = cusp_A_factory('a'), cusp_A_factory('b')

def bump(t):
    out = np.zeros_like(t)
    sel = np.abs(t) < 1.0
    out[sel] = np.exp(1.0 - 1.0 / (1.0 - t[sel] ** 2))
    return out

def window_family(ell, K):
    fam = [bump(x / ell)]
    for k in range(1, K + 1):
        fam.append(bump(x / ell) * np.cos(k * np.pi * x / ell))
        fam.append(bump(x / ell) * np.sin(k * np.pi * x / ell))
    return fam

def conv_pair(FA, FB):
    n = int(2 ** int(np.ceil(np.log2(2 * NX))))
    fa = np.fft.rfft(FA, n); fb = np.fft.rfft(FB, n)
    cc = np.fft.irfft(fa * fb, n)[:2 * NX - 1] * DX
    t = 2 * XMIN + DX * np.arange(2 * NX - 1)
    return t, cc

def star_grid(F):
    Frev = np.interp(-x, x, F, left=0.0, right=0.0)
    return np.exp(-x) * Frev

# ═══════════════════════════════════════════════════════════════════════
# (A) the matter floor under the K-scan
# ═══════════════════════════════════════════════════════════════════════
print("\n§A  matter floor K-scan (λ² = 36, 169):", flush=True)
print("    λ²    K   min(orb-a)    min(orb-b)    min(ζ) [ref]")
for lam2 in [36, 169]:
    ell = float(np.log(np.sqrt(float(lam2))))
    for K in [3, 5, 8, 12]:
        fam = window_family(ell, K)
        n = len(fam)
        stars = [star_grid(F) for F in fam]
        Qa = np.zeros((n, n)); Qb_ = np.zeros((n, n)); Qz = np.zeros((n, n))
        for i in range(n):
            for j in range(i, n):
                t, Fc = conv_pair(stars[i], fam[j])
                arch_c = W_arch_spectral(t, Fc, DX, cusp_kernel)
                Qa[i, j] = Qa[j, i] = -prime_side(t, Fc, A_a) - arch_c
                Qb_[i, j] = Qb_[j, i] = -prime_side(t, Fc, A_b) - arch_c
                bnd = np.real(mellin_at(t, Fc, 0.0) + mellin_at(t, Fc, 1.0))
                Qz[i, j] = Qz[j, i] = bnd \
                    - prime_side(t, Fc, lambda p, m: 1.0) \
                    - W_arch_classical(t, Fc)
        ea, eb, ez = eigh(Qa)[0][0], eigh(Qb_)[0][0], eigh(Qz)[0][0]
        print(f"    {lam2:4d} {K:4d}  {ea:+11.6f}  {eb:+11.6f}  {ez:+11.6f}",
              flush=True)

# ═══════════════════════════════════════════════════════════════════════
# (B) the photon balance sheet on the softest mode
# ═══════════════════════════════════════════════════════════════════════
print("\n§B  photon balance sheet (K=8): pieces on the minimal eigenvector",
      flush=True)
print("    λ²     boundary      primes       arch         total "
      "(= bnd − primes − arch)")
prev = None
LAM2S = [4, 9, 13, 25, 36, 64, 121, 169, 256, 400]
for lam2 in LAM2S:
    ell = float(np.log(np.sqrt(float(lam2))))
    fam = window_family(ell, 8)
    n = len(fam)
    stars = [star_grid(F) for F in fam]
    Bm = np.zeros((n, n)); Pm = np.zeros((n, n)); Am = np.zeros((n, n))
    for i in range(n):
        for j in range(i, n):
            t, Fc = conv_pair(stars[i], fam[j])
            Bm[i, j] = Bm[j, i] = np.real(mellin_at(t, Fc, 0.0)
                                          + mellin_at(t, Fc, 1.0))
            Pm[i, j] = Pm[j, i] = prime_side(t, Fc, lambda p, m: 1.0)
            Am[i, j] = Am[j, i] = W_arch_classical(t, Fc)
    Q = Bm - Pm - Am
    ev, V = eigh(Q)
    v0 = V[:, 0]
    b_, p_, a_ = float(v0 @ Bm @ v0), float(v0 @ Pm @ v0), float(v0 @ Am @ v0)
    tot = b_ - p_ - a_
    line = f"    {lam2:4d}  {b_:+11.5f}  {p_:+11.5f}  {a_:+11.5f}  {tot:+11.6f}"
    if prev is not None:
        db, dp, da = b_ - prev[0], p_ - prev[1], a_ - prev[2]
        line += f"   Δ: b{db:+.4f} p{dp:+.4f} a{da:+.4f}"
    prev = (b_, p_, a_)
    print(line, flush=True)

print("\n" + "=" * 76)
print(" READ: (A) does matter keep a K-stable floor while the photon's → 0?")
print(" (B) as primes enter, which column absorbs them — arch (vapor) or")
print(" boundary (pole)? The absorber IS the protection mechanism.")
print("=" * 76, flush=True)
