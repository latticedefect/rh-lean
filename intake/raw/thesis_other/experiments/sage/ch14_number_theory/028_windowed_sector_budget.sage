#!/usr/bin/env sage
# =============================================================================
# 028_windowed_sector_budget.sage — THE SHOT
#
# The genuine RH gap (receipts 024-026c; ch14 §14.11.3 sharpened) lives in the
# WINDOWED Weil quadratic form: test functions supported in [λ⁻¹, λ]. Global
# families are automatically PSD (explicit formula + known zeros); the windowed
# class is where positivity is at stake and where CCM's μ_λ program operates.
#
# THE VAPOR ARCHITECTURE'S PREDICTIONS (Tom, 2026-06-09 — the photon lives in
# the 32D rootless vapor; ζ rides only the photon line by σ-localization):
#   P1. Across the vacuum's own L-function decomposition
#         ζ_{Q(√5)} = ζ · L(s,χ₅)   (ch14 §14.5.1(H))
#       and the level-167 cuspidal sectors (orbit-a golden, orbit-b wild),
#       the windowed form's SOFT DIRECTION is the photon/ζ factor: its
#       minimal eigenvalue sits closest to zero from below.
#   P2. The Deligne-tempered cuspidal sectors are robustly positive in the
#       same window (their zeros lie low; the zero-side Gram has mass in
#       spectral reach; their prime terms carry cos(mθ_p) cancellation).
#   P3. Negativity, where it appears, carries the even/odd DOUBLET structure
#       (the chirality pair — receipts 019/020's degeneracy, read as orbit-a).
#
# METHOD:
#   §A  zeros oracles: ζ (mpmath, 100 zeros), χ₅ (Sage lcalc) — two
#       independent L-functions to validate every convention.
#   §B  the archimedean kernel K(r) is DERIVED from the oracle-validated
#       classical Weil form of 026c by narrow-band probes — no transcription
#       risk — then compared against the textbook ψ-kernel (settles the
#       026c §1 kernel mystery as a by-product).
#   §C  identity battery ON THE WINDOWED CLASS for ζ and χ₅ (geometric side
#       must equal zero side computed from actual zeros).
#   §D  the five windowed sector forms at the framework window λ² = 13
#       (and λ² = 4 control): ζ | χ₅ | ζ_{Q(√5)} | orbit-a | orbit-b,
#       cuspidal prime data EXACT from BrandtModule(167) blocks (receipt 001
#       construction; T_{p^m} by the weight-2 Hecke recursion).
#       Cuspidal archimedean kernel: ψ-form + the empirically-calibrated
#       constant; NOTE: any kernel-constant error shifts Q by c·Gram — it
#       moves eigenvalues uniformly but cannot create/destroy the parity
#       structure or the sector CONTRASTS (orbit-a vs orbit-b is exactly
#       archimedean-independent: same Γ-factor, same conductor).
#   §E  the scoreboard: P1/P2/P3 against the data.
# =============================================================================

import numpy as np
from numpy.linalg import eigh
from scipy.special import digamma as scipy_digamma
from mpmath import mp, zetazero

print("=" * 76, flush=True)
print(" 028  WINDOWED WEIL FORM — SECTOR BUDGET AT THE FRAMEWORK WINDOW")
print("=" * 76, flush=True)

mp.dps = 15
EULER_GAMMA = float(euler_gamma)

# ---------------------------------------------------------------------------
# §A  zero oracles
# ---------------------------------------------------------------------------
NZ = 100
print(f"\n§A  fetching {NZ} zeta zeros (mpmath)...", flush=True)
Z_ZETA = np.array([float(zetazero(n).imag) for n in range(1, NZ + 1)])
print(f"    γ_1 = {Z_ZETA[0]:.6f}, γ_{NZ} = {Z_ZETA[-1]:.4f}", flush=True)

print("    fetching chi_5 zeros (lcalc)...", flush=True)
chi5 = [c for c in DirichletGroup(5) if c.order() == 2][0]
Z_CHI = None
try:
    from sage.libs.lcalc.lcalc_Lfunction import Lfunction_from_character
    Lchi = Lfunction_from_character(chi5)
    zlist = Lchi.find_zeros_via_N(120)
    Z_CHI = np.array([float(z) for z in zlist if float(z) > 0])
    print(f"    chi5: {len(Z_CHI)} zeros, first = {Z_CHI[0]:.6f}, "
          f"last = {Z_CHI[-1]:.4f}", flush=True)
except Exception as e:
    print(f"    lcalc failed ({e}); chi5 oracle disabled", flush=True)

# ---------------------------------------------------------------------------
# grids and engine primitives (026c conventions, oracle-validated)
# ---------------------------------------------------------------------------
XMIN, XMAX, DX = -30.0, 8.0, 0.001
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
    """026c's oracle-validated classical archimedean term (zeta normalization):
       (log 4π + γ)F(1) + ∫₀^∞ [F(x)+e^{−x}F(−x)−2e^{−x}F(1)]/(1−e^{−2x}) dx"""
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

# prime-power table (windowed class needs only small n, but keep generous)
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
    """Σ_{p^m} Λ(p^m)·Ã(p^m)·[F(log p^m) + e^{−log p^m}F(−log p^m)].
    A_func(p, m) = the analytic-normalized Dirichlet coefficient Ã(p^m)
    (ζ: 1;  χ₅: χ₅(p)^m;  cuspidal sector: Tr 2cos(mθ) data / dim handled
    by caller)."""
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

# ---------------------------------------------------------------------------
# §B  empirical archimedean kernel from the validated classical form
# ---------------------------------------------------------------------------
print("\n§B  deriving the archimedean spectral kernel K(r) empirically", flush=True)
SIGP = 3.0   # narrow-band probes: F_ω(x) = e^{−x²/2σ²} cos(ωx), σ large ⟹ narrow in r
probe_om = np.arange(0.0, 30.001, 1.0)
K_emp = []
for om in probe_om:
    F = np.exp(-x * x / (2 * SIGP ** 2)) * np.cos(om * x)
    wr = W_arch_classical(x, F)
    r, Fh = mellin_line(x, F, DX)
    mass = np.real(np.trapezoid(Fh, r)) / (2 * np.pi)   # = g(0) = F(0) = 1
    # narrow band: W_R ≈ (1/2π)[K(ω)+K(−ω)]·(half-mass each) = K(ω)·mass (K even)
    K_emp.append(wr / mass)
K_emp = np.array(K_emp)
K_psi = np.real(scipy_digamma(0.25 + 0.5j * probe_om)) - np.log(np.pi)
print("    r      K_emp(r)    Reψ(1/4+ir/2)−logπ    diff", flush=True)
for i in [0, 2, 5, 10, 14, 20, 25, 30]:
    print(f"    {probe_om[i]:5.1f}  {K_emp[i]:+9.4f}   {K_psi[i]:+9.4f}"
          f"          {K_emp[i]-K_psi[i]:+8.4f}")
# THE FINDING (resolves 026c §1's kernel mystery): K_emp(r) ≈ −K_psi(r) + c(r)
# — the textbook ψ-kernel enters the geometric side with the OPPOSITE sign
# from the subtract-convention (IK write it additive). The slowly-varying
# residual c(r) = K_emp + K_psi is a property of THIS engine's conventions,
# identical for every L-function; calibrate it once from the probes.
c_resid = K_emp + K_psi
def c_emp_at(rr):
    return np.interp(np.abs(rr), probe_om, c_resid,
                     left=float(c_resid[0]), right=float(c_resid[-1]))

def W_arch_spectral(grid, F, dxv, kernel_at):
    r, Fh = mellin_line(grid, F, dxv)
    sel = np.abs(r) < 400
    return np.real(np.trapezoid(Fh[sel] * kernel_at(r[sel]), r[sel])) / (2 * np.pi)

# ---------------------------------------------------------------------------
# §C  identity battery on the WINDOWED class (zeta and chi5)
# ---------------------------------------------------------------------------
def bump(t):
    out = np.zeros_like(t)
    sel = np.abs(t) < 1.0
    out[sel] = np.exp(1.0 - 1.0 / (1.0 - t[sel] ** 2))
    return out

def window_family(ell, K):
    """smooth functions supported in x ∈ [−ell, ell]: bump × {1, cos, sin}."""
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

def geometric_side(t, Fc, sector):
    """sector = dict(kind, A_func, has_pole, arch)"""
    bnd = 0.0
    if sector["has_pole"]:
        bnd = np.real(mellin_at(t, Fc, 0.0) + mellin_at(t, Fc, 1.0))
    pr = prime_side(t, Fc, sector["A_func"])
    ar = sector["arch"](t, Fc)
    return bnd - pr - ar

def zero_side(t, Fc, zeros):
    r, Fh = mellin_line(t, Fc, DX)
    tot = 0.0
    for g in zeros:
        tot += np.interp(g, r, Fh.real) + np.interp(-g, r, Fh.real)
    return tot

def Fc_at_one(t, Fc):
    return float(np.interp(0.0, t, Fc))

SEC_ZETA = {"kind": "zeta", "A_func": lambda p, m: 1.0, "has_pole": True,
            "arch": lambda t, Fc: W_arch_classical(t, Fc)}
# chi5: same Γ_R(s) factor as ζ (even character); conductor 5 enters as
# −log(5)·F(1) in this engine's subtract-convention (denser zeros ⟹ smaller
# subtracted arch). Validated against the lcalc zero oracle below.
SEC_CHI = {"kind": "chi5",
           "A_func": lambda p, m: float(kronecker_symbol(p, 5)) ** m,
           "has_pole": False,
           "arch": lambda t, Fc: (W_arch_classical(t, Fc)
                                  - np.log(5.0) * Fc_at_one(t, Fc))}

print("\n§C  windowed identity battery (geom vs zero side):", flush=True)
ELL13 = float(np.log(np.sqrt(13.0)))
fam, labels = window_family(ELL13, 3)
worst = {"zeta": 0.0, "chi5": 0.0}
for name, sec, zeros in [("zeta", SEC_ZETA, Z_ZETA),
                         ("chi5", SEC_CHI, Z_CHI)]:
    if zeros is None:
        print(f"    {name}: oracle unavailable, skipped")
        continue
    for j in [0, 3, 6]:
        Fs = star_grid(fam[j])
        t, Fc = conv_pair(Fs, fam[j])
        ge = geometric_side(t, Fc, sec)
        zs = zero_side(t, Fc, zeros)
        worst[name] = max(worst[name], abs(ge - zs))
        print(f"    {name}  mode {labels[j]:6s}: geom={ge:+11.6f}  "
              f"zeros={zs:+11.6f}  |diff|={abs(ge-zs):.2e}", flush=True)
print(f"    worst: zeta {worst['zeta']:.2e}, chi5 {worst['chi5']:.2e}")

# ---------------------------------------------------------------------------
# §D  the five sector forms at the framework window
# ---------------------------------------------------------------------------
print("\n§D  building exact Brandt sector data (receipt 001 construction)...",
      flush=True)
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
    if p == 167:
        continue
    BLOCKS[p] = (sector_block(p, Wa), sector_block(p, Wb))
# ramified place: T_167 acts as -1 on orbit-a, +1 on orbit-b (session receipt)
def cusp_A_factory(which):
    """Ã_sector(p^m) = (1/dim) Σ_f 2cos(mθ_p(f)) — the dim-normalized trace of
    the m-th analytic Hecke data, via the recursion M_m = M_1·M_{m-1} − p·M_{m-2}
    on the exact rational sector block (M_0 = I, M_1 = T_p|sector)."""
    cache = {}
    def A(p, m):
        if p == 167:
            s = -1.0 if which == 'a' else 1.0
            dim = 2.0 if which == 'a' else 12.0
            return (s ** m) * (167.0 ** (-m / 2.0))  # Steinberg, per form; trace/dim same
        if p not in BLOCKS:
            return 0.0
        M1 = BLOCKS[p][0] if which == 'a' else BLOCKS[p][1]
        dim = M1.nrows()
        key = (p, m)
        if key in cache:
            return cache[key]
        M_prev, M_cur = identity_matrix(QQ, dim), M1
        for _ in range(m - 1):
            M_prev, M_cur = M_cur, M1 * M_cur - p * M_prev
        val = float(M_cur.trace()) / float(p ** (m / 2.0)) / dim
        cache[key] = val
        return val
    return A

# cuspidal archimedean kernel in THIS engine's subtract-convention:
#   K_cusp(r) = −[ 2 Re ψ(1+ir) − 2 log(2π) + log(167) ] + c(r)
# (ψ-form sign-corrected per the §B finding; c(r) the calibrated residual;
# any residual mis-calibration shifts Q by ~c·Gram — uniform, cannot create
# or destroy parity structure or sector contrasts).
def cusp_kernel(rr):
    return (-(2.0 * np.real(scipy_digamma(1.0 + 1j * rr))
              - 2.0 * np.log(2 * np.pi) + np.log(167.0))
            + c_emp_at(rr))

SEC_A = {"kind": "orbit-a", "A_func": cusp_A_factory('a'), "has_pole": False,
         "arch": lambda t, Fc: W_arch_spectral(t, Fc, DX, cusp_kernel)}
SEC_B = {"kind": "orbit-b", "A_func": cusp_A_factory('b'), "has_pole": False,
         "arch": lambda t, Fc: W_arch_spectral(t, Fc, DX, cusp_kernel)}
# Dedekind ζ_{Q(√5)} = ζ·L(χ₅): two real places ⟹ two Γ_R factors; the
# geometric side is the SUM of the ζ and χ₅ formulas (ch14 §14.5.1(H)).
SEC_DED = {"kind": "dedekind",
           "A_func": lambda p, m: 1.0 + float(kronecker_symbol(p, 5)) ** m,
           "has_pole": True,
           "arch": lambda t, Fc: (2.0 * W_arch_classical(t, Fc)
                                  - np.log(5.0) * Fc_at_one(t, Fc))}

def build_Q(sector, ell, K):
    fam, labels = window_family(ell, K)
    n = len(fam)
    stars = [star_grid(F) for F in fam]
    Q = np.zeros((n, n))
    for i in range(n):
        for j in range(i, n):
            t, Fc = conv_pair(stars[i], fam[j])
            Q[i, j] = Q[j, i] = geometric_side(t, Fc, sector)
    return Q, labels

def report(name, Q, labels, show=3):
    ev, V = eigh(Q)
    out = [f"    {name:<12s} min: " + " ".join(f"{e:+10.5f}" for e in ev[:show])]
    v0 = V[:, 0]
    even_m = np.sqrt(sum(v0[i] ** 2 for i, L in enumerate(labels) if L.startswith("even")))
    odd_m = np.sqrt(sum(v0[i] ** 2 for i, L in enumerate(labels) if L.startswith("odd")))
    gap01 = ev[1] - ev[0]
    out.append(f"                 bottom-vec even/odd mass: {even_m:.3f}/{odd_m:.3f}; "
               f"gap(1−0) = {gap01:.2e}")
    print("\n".join(out), flush=True)
    return ev, V

SECTORS = [("zeta", SEC_ZETA), ("chi5", SEC_CHI), ("Dedekind", SEC_DED),
           ("orbit-a", SEC_A), ("orbit-b", SEC_B)]

for lam2 in [4, 13]:
    ell = float(np.log(np.sqrt(float(lam2))))
    print(f"\n    ===== window λ² = {lam2}  (support [1/√{lam2}, √{lam2}], "
          f"x ∈ [−{ell:.3f}, {ell:.3f}]) =====", flush=True)
    for name, sec in SECTORS:
        Q, labels = build_Q(sec, ell, 5)
        report(name, Q, labels)

# exact archimedean-free cuspidal contrast (same Γ-factor, same conductor)
print("\n    exact cuspidal contrast (orbit-a − orbit-b), archimedean-free:")
ell = float(np.log(np.sqrt(13.0)))
fam, labels = window_family(ell, 5)
n = len(fam)
stars = [star_grid(F) for F in fam]
Qd = np.zeros((n, n))
for i in range(n):
    for j in range(i, n):
        t, Fc = conv_pair(stars[i], fam[j])
        pa = prime_side(t, Fc, SEC_A["A_func"])
        pb = prime_side(t, Fc, SEC_B["A_func"])
        Qd[i, j] = Qd[j, i] = -(pa - pb)
ev = eigh(Qd)[0]
print("    eig(QA−QB):", " ".join(f"{e:+9.5f}" for e in ev[:4]), " ... ",
      " ".join(f"{e:+9.5f}" for e in ev[-2:]))

print("\n§E  SCOREBOARD — read against the predictions:")
print("    P1 soft mode = photon/zeta line?   P2 cuspidal robustly positive?")
print("    P3 negativity carries even/odd doublet structure?")
print("=" * 76, flush=True)
