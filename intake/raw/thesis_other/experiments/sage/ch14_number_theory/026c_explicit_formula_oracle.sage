#!/usr/bin/env sage
# =============================================================================
# 026c_explicit_formula_oracle.sage          (rev 2: fixed Mellin phase sign;
#                                             added closed-form Mellin unit test)
#
# THE ORACLE. The Weil explicit formula is an IDENTITY (Iwaniec–Kowalski
# Thm 5.12, multiplicative form):
#
#   Σ_ρ F̂(ρ)  =  F̂(0) + F̂(1) − Σ_n Λ(n)·[F(n) + F♯(n)] − W_∞(F)
#
#   W_∞(F) = (1/2π) ∫_{−∞}^{∞} F̂(1/2+ir)·[ Re ψ(1/4 + ir/2) − log π ] dr
#
# F: R₊* → R admissible, F̂(z) = ∫₀^∞ F(u)u^{z−1}du, F♯(u) = u^{−1}F(1/u),
# ψ = digamma. The ψ-term carries the trivial zeros, F̂(0)+F̂(1) the pole.
# Left side computable from actual zeros (mpmath.zetazero); right side from
# grid integrals. An engine that matches the identity on a battery of test
# functions — including ones whose Mellin transform is concentrated AT the
# first zeros — is convention-verified. Only then do positivity readings
# mean anything.
#
# WHY: 026b reproduced receipt 024b's Gaussian dip (engine agreed with
# 024b's computation) but failed the archimedean-only positivity gate —
# and analytically [Reψ−logπ] ≈ −6.7 near r=0 makes −W_∞ POSITIVE for IR
# test functions. Under RH, W(f^*⋆f) = Σ_ρ|f̂(ρ)|² ≥ 0 for every
# admissible f; 024/024b/025 computed W(h_i⋆h_j) WITHOUT the star
# (CCM eq 3.10: QW(f,g) = Ψ(f^*⋆g)). This receipt adjudicates the
# conventions, audits the 024-series object, and then runs the §14.11.3
# throat-basis test on verified ground.
# =============================================================================

import numpy as np
from numpy.linalg import eigh
from numpy.polynomial.hermite import hermval
from scipy.special import digamma as scipy_digamma
from mpmath import mp, zetazero

print("=" * 76)
print(" 026c  EXPLICIT-FORMULA ORACLE + criterion-form Weil positivity")
print("=" * 76)

mp.dps = 15
NZEROS = 60
print(f"\n  fetching first {NZEROS} zeta zeros (mpmath.zetazero)...", flush=True)
GAMMAS = np.array([float(zetazero(n).imag) for n in range(1, NZEROS + 1)])
print(f"  γ_1..γ_3 = {GAMMAS[:3]},  γ_{NZEROS} = {GAMMAS[-1]:.4f}", flush=True)

# precompute ALL prime powers p^m with m·log p ≤ 16 once (vectorized sums)
print("  precomputing prime powers up to e^16 ≈ 8.9e6 ...", flush=True)
_XPP, _WPP = [], []
for p in prime_range(2, int(np.exp(16.0)) + 2):
    lp = float(np.log(p))
    m = 1
    while m * lp <= 16.0:
        _XPP.append(m * lp); _WPP.append(lp)
        m += 1
_XPP = np.array(_XPP); _WPP = np.array(_WPP)
_order = np.argsort(_XPP)
_XPP, _WPP = _XPP[_order], _WPP[_order]
print(f"  {_XPP.size} prime powers cached", flush=True)

# ---------------------------------------------------------------------------
XMIN, XMAX, DX = -60.0, 14.0, 0.002
x = np.arange(XMIN, XMAX + DX/2, DX)
NX = len(x)

def mellin_line(grid, F):
    """F̂(1/2+ir) = ∫F(x)e^{x/2}e^{irx}dx on the FFT r-grid (sorted).
    fft computes Σ G_k e^{−2πink/N}; we need Σ G_k e^{+ir x_k}
    = e^{+ir·x0} · conj(fft(G))[n] for real G, r_n = 2πn/(N·DX)."""
    G = F * np.exp(0.5 * grid)
    n = int(2 ** int(np.ceil(np.log2(2 * len(grid)))))
    spec = np.conj(np.fft.fft(G, n)) * DX
    r = 2 * np.pi * np.fft.fftfreq(n, d=DX)
    Fhat = spec * np.exp(1j * r * grid[0])
    idx = np.argsort(r)
    return r[idx], Fhat[idx]

# unit test: F = e^{−x²/2σ²} has F̂(1/2+ir) = σ√(2π)·e^{σ²(1/2+ir)²/2}
sig0 = 1.3
Ftest = np.exp(-x * x / (2 * sig0 ** 2))
r_t, Fh_t = mellin_line(x, Ftest)
exact = sig0 * np.sqrt(2 * np.pi) * np.exp(sig0 ** 2 * (0.5 + 1j * r_t) ** 2 / 2)
sel = np.abs(r_t) < 30
err = np.max(np.abs(Fh_t[sel] - exact[sel]))
print(f"\n  Mellin unit test (closed-form Gaussian): max|err| = {err:.2e}")

def mellin_at(grid, F, z):
    return np.trapezoid(F * np.exp(np.clip(z * grid, -700, 60)), grid)

def prime_side(grid, F):
    """Σ_n Λ(n)[F(log n) + e^{−log n}F(−log n)] — vectorized over the
    precomputed prime-power arrays, with dynamic support cutoff."""
    nz = np.where(np.abs(F) > 1e-18)[0]
    xmx = min(float(grid[nz[-1]]) if len(nz) else 0.0, 16.0)
    k = np.searchsorted(_XPP, xmx, side='right')
    if k == 0:
        return 0.0
    xs, ws = _XPP[:k], _WPP[:k]
    Fp = np.interp(xs, grid, F, left=0.0, right=0.0)
    Fm = np.interp(-xs, grid, F, left=0.0, right=0.0)
    return float(np.sum(ws * (Fp + np.exp(-xs) * Fm)))

def archimedean_side(grid, F):
    """Weil's classical archimedean term (= CCM 2025 eq 3.4, as receipt 024b
    transcribed):
       W_R(F) = (log 4π + γ)·F(1)
                + ∫₀^∞ [F(x) + e^{−x}F(−x) − 2e^{−x}F(1)] / (1 − e^{−2x}) dx
    in the additive variable. The integrand has a finite x→0 limit but
    suffers catastrophic cancellation on a float grid near 0 — handled by
    an analytic sliver: integrand ≈ a + bx fitted away from the noise zone."""
    Fi = lambda xx: np.interp(xx, grid, F, left=0.0, right=0.0)
    F1 = float(Fi(0.0))
    XC = 0.08
    xs = grid[grid > XC]
    num = Fi(xs) + np.exp(-xs) * Fi(-xs) - 2.0 * np.exp(-xs) * F1
    tail = np.trapezoid(num / (1.0 - np.exp(-2.0 * xs)), xs)
    # sliver [0, XC]: sample the integrand at two safe points, linear model
    def gval(xx):
        return ((Fi(xx) + np.exp(-xx) * Fi(-xx) - 2.0 * np.exp(-xx) * F1)
                / (1.0 - np.exp(-2.0 * xx)))
    g1, g2 = gval(XC / 2), gval(XC)
    sliver = XC * (1.5 * g1 - 0.5 * g2 + g2) / 2  # trapezoid of linear fit
    return (np.log(4 * np.pi) + float(euler_gamma)) * F1 + tail + sliver

def zero_side(r, Fhat):
    tot = 0.0
    for g in GAMMAS:
        tot += np.interp(g, r, Fhat.real) + np.interp(-g, r, Fhat.real)
    return tot

def engine_W(grid, F):
    return (np.real(mellin_at(grid, F, 0.0) + mellin_at(grid, F, 1.0))
            - prime_side(grid, F) - archimedean_side(grid, F))

# ═══════════════════════════════════════════════════════════════════════
# §1  THE IDENTITY BATTERY
# ═══════════════════════════════════════════════════════════════════════
print("\n§1  Identity battery: F(x)=e^{−x²/2σ²}cos(ωx), σ=1.2")
print("    " + "ω".rjust(9) + "engine (geom)".rjust(16) + "oracle (zeros)".rjust(16)
      + "|diff|".rjust(12))
SIG = 1.2
worst = 0.0
for om in [0.0, 5.0, 10.0, float(GAMMAS[0]), 16.0, float(GAMMAS[1]), 25.0]:
    F = np.exp(-x * x / (2 * SIG ** 2)) * np.cos(om * x)
    geom = engine_W(x, F)
    r, Fhat = mellin_line(x, F)
    zs = zero_side(r, Fhat)
    worst = max(worst, abs(geom - zs))
    print(f"    {om:9.4f}{geom:16.6f}{zs:16.6f}{abs(geom-zs):12.2e}")
print(f"    worst |engine − oracle| = {worst:.2e}")

print("\n§1b Identity on the 024-series objects themselves:")
def conv_pair(FA, FB):
    n = int(2 ** int(np.ceil(np.log2(2 * NX))))
    fa = np.fft.rfft(FA, n); fb = np.fft.rfft(FB, n)
    cc = np.fft.irfft(fa * fb, n)[:2 * NX - 1] * DX
    t = 2 * XMIN + DX * np.arange(2 * NX - 1)
    return t, cc
g0 = np.exp(-x * x)                 # 024b's h_0 (alpha=1)
g1 = np.exp(-x * x / 2)             # 024b's h_1 (alpha=1/2)
g0_star = np.exp(-x) * np.interp(-x, x, g0, left=0.0, right=0.0)
for lab, FA, FB in [("h0^* star h0 (criterion)", g0_star, g0),
                    ("h0 star h1   (unstarred = 024b object)", g0, g1)]:
    t, Fc = conv_pair(FA, FB)
    geom = engine_W(t, Fc)
    r, Fhat = mellin_line(t, Fc)
    zs = zero_side(r, Fhat)
    print(f"    {lab:<42s} engine={geom:+12.6f}  oracle={zs:+12.6f}  "
          f"|diff|={abs(geom-zs):.2e}")

# ═══════════════════════════════════════════════════════════════════════
# §2  Star audit on 024b's Gaussian family
# ═══════════════════════════════════════════════════════════════════════
print("\n§2  Star audit on 024b's family h_k(u)=e^{−(log u)²/(k+1)}, k=0..4")

def conv_grid(FA, FB):
    n = int(2 ** int(np.ceil(np.log2(2 * NX))))
    fa = np.fft.rfft(FA, n); fb = np.fft.rfft(FB, n)
    cc = np.fft.irfft(fa * fb, n)[:2 * NX - 1] * DX
    t = 2 * XMIN + DX * np.arange(2 * NX - 1)
    return t, cc

def star_grid(F):
    Frev = np.interp(-x, x, F, left=0.0, right=0.0)
    return np.exp(-x) * Frev

def build_Q(family, starred):
    K = len(family)
    left = [star_grid(F) for F in family] if starred else family
    Q = np.zeros((K, K))
    for i in range(K):
        for j in range(i, K):
            t, Fc = conv_grid(left[i], family[j])
            Q[i, j] = Q[j, i] = engine_W(t, Fc)
    return Q

gauss = [np.exp(-x * x / (k + 1)) for k in range(5)]
for starred, lab in [(False, "NO star  (= the 024/024b/025 object)"),
                     (True,  "WITH star (= CCM eq 3.10 criterion form)")]:
    Q = build_Q(gauss, starred)
    ev = eigh(Q)[0]
    print(f"    {lab}")
    print("      eigenvalues: " + " ".join(f"{e:+10.4f}" for e in ev))

# ═══════════════════════════════════════════════════════════════════════
# §3  THE §14.11.3 TEST — throat family, validated engine
# ═══════════════════════════════════════════════════════════════════════
print("\n§3  Criterion form on the throat (dilated even-Hermite) family")
u = np.exp(x)

def h2n(n, t):
    z = np.sqrt(2 * np.pi) * t
    coef = np.zeros(2 * n + 1); coef[-1] = 1.0
    logc = 0.25 * np.log(2 * np.pi) - 0.5 * (2 * n * np.log(2.0)
            + float(sum(np.log(np.arange(1, 2 * n + 1)))))
    return np.exp(logc) * hermval(z, coef) * np.exp(-np.pi * t * t)

def throat_family(K, c):
    return [np.sqrt(2.0) * np.exp(0.5 * x) * h2n(n, u / c) / np.sqrt(c)
            for n in range(K)]

K = 12
print("    dilation sweep (support edge ≈ c·sqrt((4K−3)/2π) crosses primes):")
for c in [0.8, 1.6, 2.5, 3.6, 4.8]:
    fam = throat_family(K, c)
    Q = build_Q(fam, True)
    ev = eigh(Q)[0]
    edge = c * np.sqrt((4 * K - 3) / (2 * np.pi))
    print(f"      c={c:4.2f} (edge≈{edge:5.1f}):  min={ev[0]:+12.6f}   "
          "evals[:3]: " + " ".join(f"{e:+10.4f}" for e in ev[:3]))

print("\n    K-scan at c=4.8 (framework window, all Ogg primes inside):")
for KK in [6, 12, 18]:
    fam = throat_family(KK, 4.8)
    Q = build_Q(fam, True)
    ev = eigh(Q)[0]
    print(f"      K={KK:3d}:  min = {ev[0]:+12.6f}   neg count "
          f"{int(np.sum(ev < -1e-7))}")

print("\n" + "=" * 76)
print(" READ: §1 must match to grid error — that validates every convention.")
print(" §2 separates the 024-series object from the criterion form.")
print(" §3 is the §14.11.3 answer on verified ground.")
print("=" * 76)
