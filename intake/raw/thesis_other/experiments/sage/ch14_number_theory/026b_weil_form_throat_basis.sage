#!/usr/bin/env sage
# =============================================================================
# 026b_weil_form_throat_basis.sage
#
# THE DECISIVE TEST (chapter 14 §14.11.3, verbatim): "build the Weil
# quadratic form Q_n from the explicit formula on test functions supported
# in [1/n,n], impose the throat's scaling structure as the archimedean
# operator, and check whether the smallest eigenvalue stays ≥ 0 where a
# generic prolate cutoff dips negative. It can come out 'no' — which is
# exactly why it is worth running."
#
# THE THROAT STRUCTURE, made precise by the 026/CCM-2024 read:
#   - The scaling operator S = −i(x∂+1/2) is the Kerr-throat dilation
#     (NHEK; ch13 §13.1.9b). Its metaplectic partner k has the even
#     Hermite functions h_{2n} as eigenbasis (= the N-grading of the
#     orthogonal polynomials, CCM 2024 Thm 3.1/5.2).
#   - The prolate operator in the Jacobi picture is DERIVED (receipt 026
#     correction):  W_λ = 8πλ²·N − J² + (2πλ²−1/4)·I,  from
#     W_λ = −∂(λ²−x²)∂ + (2πλx)² and ∂x²∂ = −S²−1/4.  Its positive
#     (IR) eigenfunctions at scale λ are Hermite-dominated; the throat
#     test family is therefore the λ-DILATED even Hermite basis
#       g_n^c(x) := h_{2n}(x/c)/√c,   n = 0..K−1,
#     whose multiplicative support [u ≲ c·√((4K+1)/2π)] is swept across
#     the primes by the dilation c — the scaling flow e^{(log c)·x∂}
#     IS the throat operator acting.
#
# THE FORM (CCM 2025 eqs 3.2–3.4, exactly as receipt 024b):
#   W(F) = ∫₀^∞ F du + ∫₀^∞ F♯ du − W_R(F) − Σ_p W_p(F),
#   W_p(F) = log p Σ_{m≥1}(F(p^m)+F♯(p^m)),
#   W_R(F) = (log 4π+γ)F(1) + ∫₁^∞(F(u)+F♯(u)−(2/u)F(1)) du/(u−u⁻¹),
# applied to F = f_i^* ⋆ f_j  (multiplicative convolution), where
#   f_n(u) = √2·u^{1/2}·g_n^c(u)   (the w∞ map: L²(R)^ev → L²(R₊*,d*u)),
#   f^*(u) = f(1/u)/u (real f).
# RH ⟺ Q = [W(f_i^*⋆f_j)] ⪰ 0 for every such family (Weil 1952; Connes
# 1999 Thm 5). The framework bet: the throat family keeps Q ⪰ 0 where
# 024b's generic Gaussians dipped to ≈ −7.5.
#
# ENGINE: all convolutions in the additive variable x = log u via FFT
# (multiplicative convolution = additive convolution of F(x):=f(e^x));
# prime terms and W_R read off the convolution grid. Float64; the dip
# scale under test is O(1), far above grid error (checked by gates).
#
# GATES (run in the same engine):
#   G1: archimedean-only Q on a narrow family must be PSD (CC 2021
#       archimedean positivity under the support condition).
#   G2: the 024b Gaussian family must reproduce the ≈ −7.5 dip at
#       N=5, P_level167 (continuity of conventions with receipt 024b).
# =============================================================================

import numpy as np
from numpy.linalg import eigh
from numpy.polynomial.hermite import hermval

print("=" * 76)
print(" 026b  WEIL FORM ON THE THROAT (DILATED PROLATE/HERMITE) BASIS")
print("=" * 76)

EULER_GAMMA = float(euler_gamma)        # Sage's Euler-Mascheroni
FW_PRIMES = [2, 3, 5, 7, 11, 13]        # the framework / level-167 window
PRIME_SETS = {
    "P_level167": FW_PRIMES,
    "P_<=30":     [2, 3, 5, 7, 11, 13, 17, 19, 23, 29],
}

# ---------------------------------------------------------------------------
# additive grid x = log u.  Left tail: F ~ e^{x/2} (slow), right: Gaussian.
XMIN, XMAX, DX = -90.0, 14.0, 0.002
x = np.arange(XMIN, XMAX + DX/2, DX)
NX = len(x)
NFFT = int(2 ** np.ceil(np.log2(2 * NX)))   # zero-padded linear convolution
u = np.exp(x)

def physicists_hermite_h2n(n, t):
    """normalized even Hermite function h_{2n}(t) with CCM convention
    (−∂²+4π²t²) h = 2π(4n+1) h:  h_n(t) = c_n H_n(√(2π) t) e^{−π t²}."""
    z = np.sqrt(2 * np.pi) * t
    coef = np.zeros(2 * n + 1); coef[-1] = 1.0
    Hval = hermval(z, coef)
    # normalization ∫ h² dt = 1:  c_n = (2π)^{1/4} / sqrt(2^{2n} (2n)!)
    logc = 0.25 * np.log(2 * np.pi) - 0.5 * (2 * n * np.log(2.0)
            + float(sum(np.log(np.arange(1, 2 * n + 1)))))
    return np.exp(logc) * Hval * np.exp(-np.pi * t * t)

def throat_family(K, c):
    """F_n(x) = f_n(e^x) with f_n(u)=√2 u^{1/2} g_n^c(u), g_n^c(t)=h_{2n}(t/c)/√c."""
    fam = []
    for n in range(K):
        g = physicists_hermite_h2n(n, u / c) / np.sqrt(c)
        fam.append(np.sqrt(2.0) * np.exp(0.5 * x) * g)
    return fam

def gaussian_family_024b(N):
    """receipt 024b's family: h_k(u) = exp(−α_k (log u)²), α_k = 1/(k+1).
    (Their Q used W(h_i ⋆ h_j) with these directly as multiplicative fns.)"""
    return [np.exp(-(1.0 / (k + 1)) * x * x) for k in range(N)]

def star(F):
    """F^*(u) = F(1/u)/u  on the grid:  F*(x) = e^{−x} F(−x).
    Implemented by reversing onto the same grid via interpolation."""
    Frev = np.interp(-x, x, F, left=0.0, right=0.0)
    return np.exp(-x) * Frev

# ---------------------------------------------------------------------------
# FFT multiplicative convolution: (A ⋆ B)(e^t) = ∫ A(e^v)B(e^{t−v})dv
def conv_grid(FA, FB):
    fa = np.fft.rfft(FA, NFFT)
    fb = np.fft.rfft(FB, NFFT)
    cc = np.fft.irfft(fa * fb, NFFT)[:2 * NX - 1] * DX
    # resulting grid: t from 2*XMIN to 2*XMAX, step DX
    t = np.arange(2 * XMIN, 2 * XMAX + DX/2, DX)[:2 * NX - 1]
    return t, cc

def weil_functional(t, Fc, primes):
    """W(F) per CCM eq 3.2–3.4 on the convolution grid (t, Fc)."""
    Fc_i = lambda tt: np.interp(tt, t, Fc, left=0.0, right=0.0)
    F0 = Fc_i(0.0)
    # boundary:  ∫F du = ∫F(e^t)e^t dt ;  ∫F♯ du = ∫F(e^t) dt
    et = np.exp(np.clip(t, -700, 50))
    bnd = np.trapz(Fc * et, t) + np.trapz(Fc, t)
    # archimedean (regularized):
    #   (log4π+γ)F(1) + ∫₀^∞ [F(x)+e^{−x}F(−x) − 2e^{−x}F(0)]/(1−e^{−2x}) dx
    tp = t[t > 1e-9]
    num = (Fc_i(tp) + np.exp(-tp) * Fc_i(-tp) - 2.0 * np.exp(-tp) * F0)
    integrand = num / (1.0 - np.exp(-2.0 * tp))
    # series value at x→0+ : (F'(0+)+F'(0-))/2 ... use small-x limit by
    # quadratic fit on first points (graded grid fine at DX=0.002)
    arch = (np.log(4 * np.pi) + EULER_GAMMA) * F0 + np.trapz(integrand, tp)
    # primes
    ptot = 0.0
    for p in primes:
        lp = np.log(float(p))
        m = 1
        while m * lp < 2 * XMAX:
            ptot += lp * (Fc_i(m * lp) + np.exp(-m * lp) * Fc_i(-m * lp))
            m += 1
    return bnd - arch - ptot

def build_Q(family, primes, hermitize=True):
    K = len(family)
    stars = [star(F) for F in family]
    Q = np.zeros((K, K))
    for i in range(K):
        for j in range(i, K):
            tt, Fc = conv_grid(stars[i], family[j])
            val = weil_functional(tt, Fc, primes)
            Q[i, j] = Q[j, i] = val
    return 0.5 * (Q + Q.T)

def report_spectrum(label, Q, show=4):
    ev, V = eigh(Q)
    mn = ev[0]
    print(f"    {label:<46s} min={mn:+10.4f}   evals[:{show}]: "
          + " ".join(f"{e:+9.3f}" for e in ev[:show]))
    return ev, V

# ═══════════════════════════════════════════════════════════════════════
# GATES
# ═══════════════════════════════════════════════════════════════════════
print("\nG1  Archimedean-only PSD gate (CC 2021 support condition):")
famN = throat_family(6, 0.8)     # narrow family, support u ≲ 1.8 < 2
Q0 = build_Q(famN, [])
report_spectrum("throat K=6, c=0.8, NO primes", Q0)

print("\nG2  Receipt-024b continuity gate (Gaussian family, N=5):")
for lab, ps in PRIME_SETS.items():
    Qg = build_Q(gaussian_family_024b(5), ps)
    report_spectrum(f"Gaussians alpha=1/(k+1), {lab}", Qg)
print("    (024b at mpmath dps=30 found ≈ −7.50 / −7.69; match ⟹ engine OK)")

# ═══════════════════════════════════════════════════════════════════════
# THE SCAN — throat family across the framework window
# ═══════════════════════════════════════════════════════════════════════
print("\nTHE SCAN  Q on the throat basis, framework primes — dilation sweep")
print("    (support edge u* ≈ c·sqrt((4K−3)/2π); primes enter as u* crosses them)")
K = 12
for c in [0.8, 1.2, 1.8, 2.5, 3.2, 4.0, 4.8]:
    edge = c * np.sqrt((4 * K - 3) / (2 * np.pi))
    fam = throat_family(K, c)
    Q = build_Q(fam, FW_PRIMES)
    ev, V = eigh(Q)
    inwin = [p for p in FW_PRIMES if p <= edge]
    print(f"    c={c:4.2f}  edge u*≈{edge:6.2f}  primes inside: {str(inwin):<22s} "
          f"min eig = {ev[0]:+10.4f}")

print("\n    mode-content of the minimal eigenvector at c=4.8 (framework window):")
fam = throat_family(K, 4.8)
Q = build_Q(fam, FW_PRIMES)
ev, V = eigh(Q)
v0 = V[:, 0]
order = np.argsort(-np.abs(v0))[:6]
print("    n (Hermite 2n):", "  ".join(f"{int(n)}:{v0[n]:+.3f}" for n in order))
print(f"    eigenvalues: " + " ".join(f"{e:+9.3f}" for e in ev[:6]))

# K-scan at the framework-covering dilation
print("\n    K-scan at c=4.8 (does the dip grow with basis size, as 025's")
print("    Gaussians did ~N², or is it stable = structural?):")
for KK in [6, 9, 12, 15, 18]:
    fam = throat_family(KK, 4.8)
    Q = build_Q(fam, FW_PRIMES)
    ev = eigh(Q)[0]
    print(f"      K={KK:3d}:  min eig = {ev[0]:+10.4f}   "
          f"(neg count: {int(np.sum(ev < -1e-8))})")

# prime-set dependence at fixed window
print("\n    prime-set dependence at c=4.8, K=12:")
for lab, ps in [("no primes", []), ("{2}", [2]), ("{2,3}", [2, 3]),
                ("{2,3,5}", [2, 3, 5]), ("{2..7}", [2, 3, 5, 7]),
                ("{2..11}", [2, 3, 5, 7, 11]), ("{2..13} FW", FW_PRIMES),
                ("{2..29}", PRIME_SETS["P_<=30"])]:
    fam = throat_family(12, 4.8)
    Q = build_Q(fam, ps)
    ev = eigh(Q)[0]
    print(f"      {lab:<12s} min eig = {ev[0]:+10.4f}")

print("\n" + "=" * 76)
print(" READ THE DATA: G1 PSD? G2 ≈ −7.5? Then: does the throat basis hold")
print(" the line across the window where the generic basis dipped — and if")
print(" not, WHERE does it break (which c, which primes, which modes)?")
print("=" * 76)
