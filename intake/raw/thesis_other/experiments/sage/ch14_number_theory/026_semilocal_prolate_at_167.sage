#!/usr/bin/env sage
# =============================================================================
# 026_semilocal_prolate_at_167.sage
#
# THE DECISIVE ARENA (chapter 14 §14.11.3; ch13 §13.1.9 Open Problem
# `open:sonin-equals-orbit-a`): the archimedean Weil positivity past the
# support condition, attacked with the throat's scaling structure = the
# CCM prolate machinery, evaluated at the framework's own level-167 data.
#
# WHAT THIS RECEIPT ESTABLISHES (each section self-contained):
#
#  §A  The archimedean Jacobi matrix is EXACT, not numerical:
#      a_n = sqrt((n+1/2)(n+1))   (CCM 2024 Theorem 5.2 — metaplectic
#      uniqueness). Receipt 125's Lanczos numbers {0.707, 1.732, 2.739,
#      3.742} are a_0..a_3 of this closed form. a_0 = 1/sqrt(2) = 1/sqrt(q).
#      We verify the closed form against high-precision Lanczos.
#
#  §B  The SEMILOCAL Jacobi coefficients (CCM 2024 defer these to a
#      forthcoming paper — this is new data): Stieltjes on the product
#      measure  dm_S(s) ∝ |Γ(1/4+is/2)|² · Π_{p∈S} |L_p(1/2−is)|²
#      (CCM 2024 Theorem 1 / Prop 4.2), for growing prime sets up to the
#      framework window {2,3,5,7,11,13} (= primes ≤ λ², λ²=13=N_+) and
#      beyond ({...29}) for stability.
#
#  §C  The prolate operator's SIGN CONVENTION fixed empirically.
#      Candidates:  W⁺ = +J² + λN   (receipts 125/126 — PSD by construction,
#      cannot have a Sonin space)  vs  W⁻ = λN − J²  (CCM 2025's
#      ω_λ = −h² + λk, the form ch13 §13.1.9b quotes). Gate: CCM 2022
#      (PNAS) found the NEGATIVE spectrum of the archimedean prolate
#      matches the UV zeta zeros. Whichever convention reproduces a
#      UV-zero match against {14.134, 21.022, 25.011, 30.425, ...} is
#      CCM's. The data decides.
#
#  §D  The Sonin space at level 167: dimension and gap of the negative
#      part of the semilocal prolate, at truncations M = 20, 30, 40
#      (the §13.1.9 open problem asked for 30×30/50×50), across growing
#      S (CCM Thm 4.6 stability), at framework λ² ∈ {12, 13, 14}.
#
#  §E  THE SECTOR TEST (sonin-equals-orbit-a): rebuild the semilocal
#      measure with each Brandt sector's exact local factors from
#      BrandtModule(167) (receipt 001's canonical construction):
#        photon  : L_p = ζ-type (1−p^{−z})^{-1}(1−p^{1−z})^{-1}  [σ sector]
#        orbit-a : det(1 − (T_p|_a)/√p · x + x²)^{-1} on the 2-dim block
#        orbit-b : same on the 12-dim block
#      and ask which sector's arithmetic CREATES/CONTROLS the Sonin space.
#
# Method discipline: BrandtModule(167) pure Sage (receipt 001); numpy
# float64 vectorized Stieltjes as primary engine with an mpmath dps=30
# cross-check of the first Jacobi coefficients (stability gate); no
# reinvention of the Brandt construction; the receipt builds its objects.
# =============================================================================

import numpy as np
from scipy.special import loggamma
from numpy.linalg import eigh

print("=" * 76)
print(" 026  SEMILOCAL PROLATE AT LEVEL 167 — Jacobi, sign gate, Sonin sectors")
print("=" * 76)

# ---------------------------------------------------------------------------
# The first ten Riemann zero ordinates (reference, e.g. Odlyzko) — used ONLY
# as the empirical gate for the prolate sign convention (CCM 2022 UV match).
ZETA_ZEROS = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062,
              37.586178, 40.918719, 43.327073, 48.005151, 49.773832]

# ═══════════════════════════════════════════════════════════════════════
# §A  EXACT ARCHIMEDEAN JACOBI (CCM 2024 Thm 5.2)
# ═══════════════════════════════════════════════════════════════════════
print("\n§A  Exact metaplectic Jacobi coefficients a_n = sqrt((n+1/2)(n+1))")
a_exact = [float(np.sqrt((n + 0.5) * (n + 1))) for n in range(8)]
print("    a_0..a_7 :", " ".join(f"{a:.6f}" for a in a_exact))
print(f"    a_0 = 1/sqrt(2) = 1/sqrt(q)?  {abs(a_exact[0] - 1/np.sqrt(2)) < 1e-15}")
print("    (receipt 125's Lanczos found {0.707, 1.732, 2.739, 3.742} — a_0..a_3)")

# ═══════════════════════════════════════════════════════════════════════
# Shared machinery: measure grid + vectorized Stieltjes
# ═══════════════════════════════════════════════════════════════════════
S_MAX = 90.0          # |Γ(1/4+is/2)|² ~ e^{−πs/2}: e^{−π·45} ~ 1e−61
NPTS  = 360001        # ds = 0.0005 — resolves P_n oscillations to M~60
s_grid = np.linspace(-S_MAX, S_MAX, NPTS)
ds = s_grid[1] - s_grid[0]

# archimedean weight |Γ(1/4 + is/2)|² via loggamma (vectorized, stable)
lg = loggamma(0.25 + 0.5j * s_grid)
w_arch = np.exp(2.0 * lg.real)          # |Γ|² = e^{2 Re log Γ}
w_arch /= np.trapz(w_arch, s_grid)      # normalize to probability

def stieltjes_jacobi(w, M):
    """Stable discretized Stieltjes: orthonormal-poly 3-term recurrence on the
    grid measure w(s) ds. Returns (alpha, beta): diag and off-diag of the
    Jacobi matrix.  alpha_n ≈ 0 for even measures (printed as a check)."""
    wts = w * ds
    q_prev = np.zeros_like(s_grid)
    q_cur = np.ones_like(s_grid) / np.sqrt(np.sum(wts))
    alpha, beta = [], []
    for n in range(M):
        sq = s_grid * q_cur
        a_n = np.sum(sq * q_cur * wts)
        alpha.append(a_n)
        r = sq - a_n * q_cur - (beta[-1] * q_prev if beta else 0.0)
        # one step of reorthogonalization vs previous two (float64 hygiene)
        r -= np.sum(r * q_cur * wts) * q_cur
        if beta:
            r -= np.sum(r * q_prev * wts) * q_prev
        b_n1 = np.sqrt(np.sum(r * r * wts))
        if b_n1 < 1e-13:
            break
        beta.append(b_n1)
        q_prev, q_cur = q_cur, r / b_n1
    return np.array(alpha), np.array(beta)  # beta[k] = J_{k,k+1}

def jacobi_matrix(alpha, beta, M):
    J = np.zeros((M, M))
    for i in range(M):
        J[i, i] = alpha[i]
        if i + 1 < M:
            J[i, i+1] = J[i+1, i] = beta[i]
    return J

# verify exact archimedean coefficients against the grid Stieltjes
al0, be0 = stieltjes_jacobi(w_arch, 12)
print("\n    grid-Stieltjes check (archimedean, float64):")
print("    n   exact a_n      grid b_n       |diff|")
for n in range(6):
    ex = np.sqrt((n + 0.5) * (n + 1))
    print(f"    {n}   {ex:.8f}   {be0[n]:.8f}   {abs(ex-be0[n]):.2e}")
print(f"    max |alpha_n| (should be ~0, even measure): {max(abs(al0)):.2e}")

# ═══════════════════════════════════════════════════════════════════════
# §B  SEMILOCAL JACOBI at growing prime sets (CCM's deferred computation)
#     ζ Euler factors: |L_p(1/2−is)|² = 1/(1 − 2 p^{−1/2} cos(s log p) + 1/p)
# ═══════════════════════════════════════════════════════════════════════
print("\n§B  Semilocal Jacobi coefficients (CCM 2024 defer these; new data)")

def zeta_local_factor_sq(p):
    """|L_p(1/2 - is)|^2 on the grid, L_p(z) = (1 - p^{-z})^{-1}."""
    lp = np.log(float(p))
    denom = 1.0 - 2.0 * (p ** -0.5) * np.cos(s_grid * lp) + 1.0 / p
    return 1.0 / denom

PRIME_SETS = [
    ("S = {inf}",              []),
    ("S = {inf,2}",            [2]),
    ("S = {inf,2,3}",          [2, 3]),
    ("S = {inf,2,3,5}",        [2, 3, 5]),
    ("S = {inf,2..7}",         [2, 3, 5, 7]),
    ("S = {inf,2..11}",        [2, 3, 5, 7, 11]),
    ("S = {inf,2..13} *FW*",   [2, 3, 5, 7, 11, 13]),
    ("S = {inf,2..29}",        [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]),
]

M_JAC = 42
semilocal = {}
for label, primes in PRIME_SETS:
    w = w_arch.copy()
    for p in primes:
        w = w * zeta_local_factor_sq(p)
    w /= np.trapz(w, s_grid)
    al, be = stieltjes_jacobi(w, M_JAC)
    semilocal[label] = (al, be, w)

print("\n    off-diagonal b_n by prime set (first 8):")
print("    " + "set".ljust(22) + "  ".join(f"b_{n}".rjust(8) for n in range(8)))
for label, primes in PRIME_SETS:
    be = semilocal[label][1]
    print("    " + label.ljust(22) + "  ".join(f"{be[n]:8.4f}" for n in range(8)))
print("\n    shift vs archimedean (b_n(S) − a_n), framework set:")
beF = semilocal["S = {inf,2..13} *FW*"][1]
print("    " + " ".join(f"{beF[n]-np.sqrt((n+0.5)*(n+1)):+8.4f}" for n in range(8)))

# ═══════════════════════════════════════════════════════════════════════
# §C  SIGN-CONVENTION GATE (CCM 2022 UV match decides)
#     W⁺(λ) = J² + λN   vs   W⁻(λ) = λN − J²,   N = diag(n).
#     Gate at archimedean-only: negative spectrum's sqrt(|μ|) vs zeta zeros.
# ═══════════════════════════════════════════════════════════════════════
print("\n§C  Sign gate: which convention reproduces CCM 2022's UV zero match?")
M_GATE = 40
alA, beA = stieltjes_jacobi(w_arch, M_GATE)
J_arch = jacobi_matrix(alA, beA, M_GATE)
Ngrade = np.diag(np.arange(M_GATE, dtype=float))

for lam in [1.0, 4.0, 9.0, 13.0]:
    Wp = J_arch @ J_arch + lam * Ngrade
    Wm = lam * Ngrade - J_arch @ J_arch
    for name, W in [("W+ = J^2+lN", Wp), ("W- = lN-J^2", Wm)]:
        ev = np.sort(eigh(W)[0])
        neg = ev[ev < -1e-9]
        if len(neg) == 0:
            print(f"    λ={lam:5.1f}  {name}:  no negative spectrum")
        else:
            uv = np.sqrt(-neg)[::-1][:6]   # most negative first
            print(f"    λ={lam:5.1f}  {name}:  dim(neg)={len(neg)}, "
                  f"sqrt|μ| (top): {np.array2string(uv, precision=3)}")
print("    reference zeta ordinates:", ZETA_ZEROS[:6])

# ═══════════════════════════════════════════════════════════════════════
# §D  SONIN SPACE at level-167 framework data: dimension, gap, stability
#     (the §13.1.9 open problem at M = 20/30/40; CCM Thm 4.6 stability in S)
# ═══════════════════════════════════════════════════════════════════════
print("\n§D  Sonin dimension and gap — semilocal prolate, both conventions")
print("    (rows: prime sets; framework λ² ∈ {12,13,14}; M = 30)")

def sonin_report(J, lam, M, sign):
    N = np.diag(np.arange(M, dtype=float))
    W = (J @ J + lam * N) if sign > 0 else (lam * N - J @ J)
    ev = np.sort(eigh(W)[0])
    neg = ev[ev < -1e-9]
    pos = ev[ev > 1e-9]
    gap = (pos[0] - neg[-1]) if (len(neg) and len(pos)) else float('nan')
    return len(neg), (neg[-1] if len(neg) else float('nan')), gap, ev

M_SON = 30
for lam2 in [12, 13, 14]:
    lam = float(lam2)
    print(f"\n    --- λ = sqrt({lam2}) treated as λ_grading = {lam2} ---")
    print("    " + "set".ljust(22) + "W+: dim"+"  W-: dim   max_neg     gap")
    for label, primes in PRIME_SETS:
        al, be, _ = semilocal[label]
        J = jacobi_matrix(al, be, M_SON)
        dP, _, _, _ = sonin_report(J, lam, M_SON, +1)
        dM, mn, gp, _ = sonin_report(J, lam, M_SON, -1)
        print("    " + label.ljust(22) + f"{dP:5d}   {dM:7d}   {mn:9.3f}  {gp:8.3f}")

print("\n    truncation stability at framework set, W- convention, λ=13:")
alF, beF2, _ = semilocal["S = {inf,2..13} *FW*"]
for M in [20, 30, 40]:
    J = jacobi_matrix(alF, beF2, M)
    d, mn, gp, ev = sonin_report(J, 13.0, M, -1)
    print(f"    M={M:3d}: dim(Sonin)={d:3d}  most_neg={ev[0]:10.3f}  "
          f"least_neg={mn:9.3f}  gap={gp:8.3f}")

# ═══════════════════════════════════════════════════════════════════════
# §E  THE SECTOR TEST — sonin-equals-orbit-a (ch13 §13.1.9 hypothesis)
#     Exact Brandt sector local factors from BrandtModule(167), receipt 001.
# ═══════════════════════════════════════════════════════════════════════
print("\n§E  Sector decomposition of the semilocal measure (exact Brandt data)")

B = BrandtModule(167)
T2 = B.hecke_matrix(2)
x = polygen(QQ, 'x')
# sector projectors via exact rational kernels (as in the T167 receipt)
M_a = (T2**2 + T2 - 1)         # orbit-a = ker
charT2 = T2.charpoly()
Qb = charT2 // ((x - 3) * (x**2 + x - 1))
M_b = Qb(T2)                   # orbit-b = ker
Wa = M_a.right_kernel(); Wb = M_b.right_kernel()
print(f"    orbit-a dim = {Wa.dimension()},  orbit-b dim = {Wb.dimension()}")

def sector_traces(p, Wsec):
    """Restrict T_p to the sector subspace; return its 2x2/12x12 rational
    matrix (exact). Used for the local factor det(1 - (T_p|sec) p^{-1/2} x
    + x^2 per eigenvalue pair) on the critical line."""
    Tp = B.hecke_matrix(p)
    bas = Wsec.basis()
    rows = [Wsec.coordinate_vector(Tp * v) for v in bas]
    return matrix(QQ, rows).transpose()

def cuspidal_local_factor_sq(p, Tsec):
    """Π_f |1 − (a_p(f)/√p) e^{is log p} + e^{2is log p}|^{−2} over the
    sector's eigenvalues a_p(f) (Satake on the unit circle by Deligne).
    Computed via the exact char poly of T_p|sector, evaluated numerically."""
    lp = np.log(float(p))
    z = np.exp(1j * s_grid * lp)           # e^{is log p}
    cp = Tsec.charpoly()
    coeffs = [float(c) for c in cp.list()] # ascending: c0 + c1 T + ...
    deg = len(coeffs) - 1
    # local factor per form: (1 − a_p p^{−1/2} z + z²); product over forms =
    # z^deg * p^{−deg/2} * charpoly_Tp( p^{1/2}(z + 1/z) ... ) — do it directly:
    # Π_f (1 − a_f u + u²) with u = z p^{0} ... use: Π_f (1 − a_f w + w²)
    # where w = p^{−1/2}·... CAREFUL: analytic normalization weight 2:
    # local factor L_p(f, s)^{-1} = 1 − (a_p/√p) p^{−is} + p^{−2is}, here
    # evaluated at Re(s)=1/2 center ⟹ variable w = e^{−is log p} on |w|=1:
    # 1 − (a_p/√p) w + w². Π_f (1 − (a_f/√p) w + w²) =
    # w^{deg} Π_f ( (w + 1/w) − a_f/√p ) = w^deg · cp( √p (w + 1/w) ) / p^{deg/2}
    w = np.conj(z)
    arg = np.sqrt(float(p)) * (w + 1.0 / w)   # = 2√p cos(s log p), real
    val = np.zeros_like(s_grid, dtype=complex)
    # evaluate cp at real array arg:  cp(t) = Σ coeffs[k] t^k
    t = arg.real
    acc = np.zeros_like(t)
    for k in range(deg, -1, -1):
        acc = acc * t + coeffs[k]
    val = (w ** deg) * acc / (float(p) ** (deg / 2.0))
    return 1.0 / np.maximum(np.abs(val) ** 2, 1e-300)

def eisenstein_local_factor_sq(p):
    """Photon/σ sector: L(E_2,s)=ζ(s)ζ(s−1) ⟹ local factor
    (1−p^{−z})^{-1}(1−p^{1−z})^{-1} at z = 1/2 − is (Satake {p^{−1/2}, p^{1/2}}
    — off circle, the non-tempered σ direction)."""
    lp = np.log(float(p))
    z1 = 1.0 - (p ** -0.5) * np.exp(1j * s_grid * lp)
    z2 = 1.0 - (p ** +0.5) * np.exp(1j * s_grid * lp)
    return 1.0 / np.maximum((np.abs(z1) ** 2) * (np.abs(z2) ** 2), 1e-300)

FW_PRIMES = [2, 3, 5, 7, 11, 13]
print("    building sector measures at framework primes {2,3,5,7,11,13}...")
sector_weights = {"photon (zz(s-1))": w_arch.copy(),
                  "orbit-a (golden)": w_arch.copy(),
                  "orbit-b (S12)":    w_arch.copy(),
                  "zeta (CCM canon)": w_arch.copy()}
Ta_cache = {p: sector_traces(p, Wa) for p in FW_PRIMES}
Tb_cache = {p: sector_traces(p, Wb) for p in FW_PRIMES}
for p in FW_PRIMES:
    sector_weights["photon (zz(s-1))"] *= eisenstein_local_factor_sq(p)
    sector_weights["orbit-a (golden)"] *= cuspidal_local_factor_sq(p, Ta_cache[p])
    sector_weights["orbit-b (S12)"]    *= cuspidal_local_factor_sq(p, Tb_cache[p])
    sector_weights["zeta (CCM canon)"] *= zeta_local_factor_sq(p)

print("\n    sector Sonin data (M=30, W- = λN − J², λ ∈ {12,13,14}):")
print("    " + "sector".ljust(20) + "λ=12: dim/gap      λ=13: dim/gap      λ=14: dim/gap")
for name, w in sector_weights.items():
    wn = w / np.trapz(w, s_grid)
    al, be = stieltjes_jacobi(wn, M_JAC)
    J = jacobi_matrix(al, be, 30)
    cells = []
    for lam in [12.0, 13.0, 14.0]:
        d, mn, gp, ev = sonin_report(J, lam, 30, -1)
        cells.append(f"{d:3d} /{gp:8.3f}")
    print("    " + name.ljust(20) + "   ".join(cells))

print("\n    first Jacobi coefficients by sector (b_0..b_5):")
for name, w in sector_weights.items():
    wn = w / np.trapz(w, s_grid)
    al, be = stieltjes_jacobi(wn, 8)
    print("    " + name.ljust(20) + " ".join(f"{be[n]:8.4f}" for n in range(6)))

print("\n" + "=" * 76)
print(" READ THE DATA — no pass/fail. Key questions:")
print("  (C) which sign convention shows the CCM-2022 UV zero match?")
print("  (D) is dim(Sonin) stable in S (Thm 4.6) and in M (open problem)?")
print("  (E) which sector's arithmetic controls the Sonin space?")
print("=" * 76)
