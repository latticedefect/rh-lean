#!/usr/bin/env sage
# =============================================================================
# 028b_window_sweep_photon_margin.sage — the λ-sweep of the windowed budget
#
# Receipt 028 found, at the framework window λ²=13: all five sector forms
# positive; the photon/ζ line is the SOFT MODE (70× less margin than the
# Deligne cuspidal sectors); ζ's bottom pair near-degenerate with parity
# mixing growing toward the window — the doublet forming.
#
# THIS RECEIPT: sweep the window λ² ∈ {4, 13, 36, 64, 121, 169}. The
# convolution f^*⋆f has support [λ^{-2}, λ²], so the prime side engages all
# p^m ≤ λ²: the sweep crosses {2,3}, {..13}, {..36}, {..64}, {..121}, {..169}.
# Questions:
#   Q1  does the photon line's windowed minimum stay ≥ 0 as primes pour in
#       (RH says yes in-reach) — and is the margin TREND uniform-tiny
#       (symmetry protection, no slack at every window) or decaying
#       (a μ_λ → 0-style trend on the honest smooth class)?
#   Q2  do the cuspidal margins STAY an order above the photon's (the
#       σ-localization contrast persists across windows)?
#   Q3  the doublet: bottom-pair gap and parity mixing vs λ².
# Per-window oracle rows (ζ via mpmath zeros, χ₅ via lcalc) give each row
# its own engine error bar.
#
# Machinery: 028's oracle-validated engine verbatim (classical archimedean
# for ζ/χ₅/Dedekind; sign-corrected ψ-kernel + calibrated residual for the
# cuspidal sectors; exact Brandt blocks for orbit-a/b prime data).
# =============================================================================

import numpy as np, os
from numpy.linalg import eigh
from scipy.special import digamma as scipy_digamma
from mpmath import mp, zetazero

print("=" * 76, flush=True)
print(" 028b  WINDOW SWEEP — the photon margin across prime crossings")
print("=" * 76, flush=True)

mp.dps = 15
EULER_GAMMA = float(euler_gamma)
OUTDIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")

# ---------------------------------------------------------------------------
# §A zeros (cached)
NZ = 100
zcache = os.path.join(OUTDIR, "zeta_zeros_100.npy")
if os.path.exists(zcache):
    Z_ZETA = np.load(zcache)
    print(f"\n§A  ζ zeros loaded from cache ({len(Z_ZETA)})", flush=True)
else:
    print(f"\n§A  fetching {NZ} zeta zeros...", flush=True)
    Z_ZETA = np.array([float(zetazero(n).imag) for n in range(1, NZ + 1)])
    np.save(zcache, Z_ZETA)
Z_CHI = None
try:
    from sage.libs.lcalc.lcalc_Lfunction import Lfunction_from_character
    chi5 = [c for c in DirichletGroup(5) if c.order() == 2][0]
    Lchi = Lfunction_from_character(chi5)
    Z_CHI = np.array([float(z) for z in Lchi.find_zeros_via_N(120) if float(z) > 0])
    print(f"    χ₅ zeros: {len(Z_CHI)}", flush=True)
except Exception as e:
    print(f"    lcalc unavailable ({e})", flush=True)

# ---------------------------------------------------------------------------
# grids + engine (028 conventions)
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

# empirical kernel residual (probes, as in 028)
SIGP = 3.0
probe_om = np.arange(0.0, 30.001, 1.0)
K_emp = []
for om in probe_om:
    F = np.exp(-x * x / (2 * SIGP ** 2)) * np.cos(om * x)
    wr = W_arch_classical(x, F)
    K_emp.append(wr)
K_emp = np.array(K_emp)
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
              - 2.0 * np.log(2 * np.pi) + np.log(167.0))
            + c_emp_at(rr))

def Fc_at_one(t, Fc):
    return float(np.interp(0.0, t, Fc))

# Brandt sector data
print("    building Brandt blocks (p ≤ 200)...", flush=True)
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
BLOCKS = {}
for p in prime_range(2, 200):
    if p != 167:
        BLOCKS[p] = (sector_block(p, Wa), sector_block(p, Wb))

def cusp_A_factory(which):
    """Ã(p^m) = (1/dim)·Σ_f (α̃_f^m + β̃_f^m) = (1/dim)·Σ_f 2cos(mθ_p(f)) —
    the POWER SUM of the Satake pair (the −L'/L Dirichlet coefficient), NOT
    the Hecke eigenvalue a_{p^m} (homogeneous sum). Power-sum recursion on
    the exact sector block: S_0 = 2·I, S_1 = T_p|sec, S_m = S_1·S_{m−1}
    − p·S_{m−2}  (per form: α^m+β^m with αβ = p, α+β = a_p)."""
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
        S_prev = 2 * identity_matrix(QQ, dim)   # power sum at m = 0
        S_cur = M1                               # power sum at m = 1
        for _ in range(m - 1):
            S_prev, S_cur = S_cur, M1 * S_cur - p * S_prev
        val = float(S_cur.trace()) / float(p ** (m / 2.0)) / dim
        cache[key] = val
        return val
    return A

SECTORS = {
 "zeta":    {"A_func": lambda p, m: 1.0, "has_pole": True,
             "arch": lambda t, Fc: W_arch_classical(t, Fc)},
 "chi5":    {"A_func": lambda p, m: float(kronecker_symbol(p, 5)) ** m,
             "has_pole": False,
             "arch": lambda t, Fc: (W_arch_classical(t, Fc)
                                    - np.log(5.0) * Fc_at_one(t, Fc))},
 "orbit-a": {"A_func": cusp_A_factory('a'), "has_pole": False,
             "arch": lambda t, Fc: W_arch_spectral(t, Fc, DX, cusp_kernel)},
 "orbit-b": {"A_func": cusp_A_factory('b'), "has_pole": False,
             "arch": lambda t, Fc: W_arch_spectral(t, Fc, DX, cusp_kernel)},
}

def bump(t):
    out = np.zeros_like(t)
    sel = np.abs(t) < 1.0
    out[sel] = np.exp(1.0 - 1.0 / (1.0 - t[sel] ** 2))
    return out

def window_family(ell, K):
    fam, labels = [], []
    b = bump(x / ell)
    fam.append(b); labels.append("even0")
    for k in range(1, K + 1):
        fam.append(b * np.cos(k * np.pi * x / ell)); labels.append(f"even{k}")
        fam.append(b * np.sin(k * np.pi * x / ell)); labels.append(f"odd{k}")
    return fam, labels

def conv_pair(FA, FB):
    n = int(2 ** int(np.ceil(np.log2(2 * NX))))
    fa = np.fft.rfft(FA, n); fb = np.fft.rfft(FB, n)
    cc = np.fft.irfft(fa * fb, n)[:2 * NX - 1] * DX
    t = 2 * XMIN + DX * np.arange(2 * NX - 1)
    return t, cc

def star_grid(F):
    Frev = np.interp(-x, x, F, left=0.0, right=0.0)
    return np.exp(-x) * Frev

def geometric_side(t, Fc, sec):
    bnd = 0.0
    if sec["has_pole"]:
        bnd = np.real(mellin_at(t, Fc, 0.0) + mellin_at(t, Fc, 1.0))
    return bnd - prime_side(t, Fc, sec["A_func"]) - sec["arch"](t, Fc)

def zero_side(t, Fc, zeros):
    r, Fh = mellin_line(t, Fc, DX)
    tot = 0.0
    for g in zeros:
        tot += np.interp(g, r, Fh.real) + np.interp(-g, r, Fh.real)
    return tot

# ---------------------------------------------------------------------------
# §B  the sweep
# ---------------------------------------------------------------------------
LAM2S = [4, 13, 36, 64, 121, 169]
KMODES = 5
print("\n§B  sweep: windowed minima and doublet data per sector", flush=True)
print("    λ²    primes-in-conv-reach        sector minima "
      "[zeta | chi5 | orb-a | orb-b]      engine-err(ζ,χ)")

results = {}
for lam2 in LAM2S:
    ell = float(np.log(np.sqrt(float(lam2))))
    fam, labels = window_family(ell, KMODES)
    n = len(fam)
    stars = [star_grid(F) for F in fam]
    convs = {}
    for i in range(n):
        for j in range(i, n):
            convs[(i, j)] = conv_pair(stars[i], fam[j])
    row = {}
    for name, sec in SECTORS.items():
        Q = np.zeros((n, n))
        for i in range(n):
            for j in range(i, n):
                t, Fc = convs[(i, j)]
                Q[i, j] = Q[j, i] = geometric_side(t, Fc, sec)
        ev, V = eigh(Q)
        v0 = V[:, 0]
        even_m = np.sqrt(sum(v0[i] ** 2 for i, L in enumerate(labels)
                             if L.startswith("even")))
        odd_m = np.sqrt(sum(v0[i] ** 2 for i, L in enumerate(labels)
                            if L.startswith("odd")))
        row[name] = dict(ev=ev, parity=(even_m, odd_m), gap=ev[1] - ev[0])
    # engine error bars: oracle on the highest even mode
    jtest = 2 * KMODES - 1
    t, Fc = convs[(jtest, jtest)]
    errz = abs(geometric_side(t, Fc, SECTORS["zeta"]) - zero_side(t, Fc, Z_ZETA))
    errc = (abs(geometric_side(t, Fc, SECTORS["chi5"]) - zero_side(t, Fc, Z_CHI))
            if Z_CHI is not None else float('nan'))
    pin = [p for p in prime_range(2, lam2 + 1)]
    results[lam2] = row
    print(f"    {lam2:4d}  p ≤ {max(pin):3d} ({len(pin):2d} primes)   "
          f"[{row['zeta']['ev'][0]:+9.5f} | {row['chi5']['ev'][0]:+9.5f} | "
          f"{row['orbit-a']['ev'][0]:+9.5f} | {row['orbit-b']['ev'][0]:+9.5f}]"
          f"   ({errz:.1e},{errc:.1e})", flush=True)

print("\n§C  the photon line in detail (doublet + parity trend):")
print("    λ²    min(ζ)      gap(1−0)    even/odd mass    margin ratio "
      "min(cusp)/min(ζ)")
for lam2 in LAM2S:
    r = results[lam2]
    pe, po = r["zeta"]["parity"]
    ratio = min(r["orbit-a"]["ev"][0], r["orbit-b"]["ev"][0]) / r["zeta"]["ev"][0] \
        if r["zeta"]["ev"][0] != 0 else float('inf')
    print(f"    {lam2:4d}  {r['zeta']['ev'][0]:+9.5f}  {r['zeta']['gap']:9.2e}"
          f"   {pe:.3f}/{po:.3f}      {ratio:8.1f}", flush=True)

print("\n§D  cuspidal margin trend (the Deligne sectors):")
print("    λ²    min(orb-a)   2nd(orb-a)   min(orb-b)   2nd(orb-b)")
for lam2 in LAM2S:
    ra, rb = results[lam2]["orbit-a"]["ev"], results[lam2]["orbit-b"]["ev"]
    print(f"    {lam2:4d}  {ra[0]:+10.5f}  {ra[1]:+10.5f}  "
          f"{rb[0]:+10.5f}  {rb[1]:+10.5f}")

print("\n" + "=" * 76)
print(" READ: Q1 photon stays ≥ 0 with what margin trend? Q2 does the")
print(" cuspidal/photon margin ratio persist? Q3 doublet trend.")
print("=" * 76, flush=True)
