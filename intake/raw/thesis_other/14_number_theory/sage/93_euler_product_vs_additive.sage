"""
93_euler_product_vs_additive.sage
EXPERIMENT: Multiplicative (Euler product) vs additive (log-derivative sum)
assembly of the photon's contribution on the critical line.

Script 92 showed: the additive sum Σ σ₁(p)/√p · cos(t·log p) oscillates
and loses its dominance at t > 0. But the Euler product MULTIPLIES local
factors — does the multiplicative structure preserve the dominance?

At each prime p, the photon's local Euler factor is:
  (1 - p^{-s})^{-1} · (1 - p^{1-s})^{-1}  [for ζ(s)·ζ(s-1)]

On Re(s) = 1/2: each factor has modulus controlled by |1 - p^{-1/2±it}|.

OUTPUT: data tables only. Interpretation in the working document.
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" EXPERIMENT: EULER PRODUCT vs ADDITIVE ON THE CRITICAL LINE")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1 THE LOCAL EULER FACTOR MODULUS AT EACH PRIME
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 LOCAL EULER FACTOR |P_p(s)|^{-1} ON Re(s) = 1/2")
print("-" * 60)

# For ζ(s): local factor = (1 - p^{-s})^{-1}
# |1 - p^{-1/2-it}|^2 = 1 - 2p^{-1/2}cos(t·log p) + p^{-1}
# = 1 + 1/p - (2/√p)·cos(t·log p)

gamma1 = 14.134725

print(f"  |1 - p^{{-s}}|^2 at s = 1/2 + it for t = 0, gamma_1, 2*gamma_1")
print()
print(f"  {'p':>4s} {'|1-p^-s|^2 t=0':>16s} {'t=gamma1':>16s} {'t=2*gamma1':>16s} {'1/|..|^2 t=0':>14s}")
print("  " + "-" * 64)

for p in prime_range(2, 50):
    p_f = float(p)
    for t_label, t in [("t=0", 0), ("t=g1", gamma1), ("t=2g1", 2*gamma1)]:
        mod_sq = 1 + 1/p_f - 2/np.sqrt(p_f) * np.cos(t * np.log(p_f))
        if t_label == "t=0":
            v0 = mod_sq
            inv0 = 1/mod_sq
        elif t_label == "t=g1":
            v1 = mod_sq
        else:
            v2 = mod_sq
    print(f"  {int(p):>4d} {v0:>16.6f} {v1:>16.6f} {v2:>16.6f} {inv0:>14.6f}")

# ═══════════════════════════════════════════════════════════════════════
# §2 CUMULATIVE EULER PRODUCT ON THE CRITICAL LINE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 CUMULATIVE EULER PRODUCT |Π_p (1-p^{-s})^{-1}| ON Re(s) = 1/2")
print("-" * 60)

# The partial Euler product: Π_{p≤N} |1 - p^{-s}|^{-1}
# At s = 1/2: diverges (ζ has a pole at s=1, nearby)
# At s = 1/2 + it for t > 0: the product should converge to |ζ(1/2+it)|

print(f"  {'N':>6s} {'|prod| t=0':>14s} {'|prod| t=g1':>14s} {'|prod| t=10':>14s} {'|prod| t=50':>14s}")
print("  " + "-" * 56)

t_values = [0, gamma1, 10.0, 50.0]

for N in [5, 10, 20, 50, 100, 200, 500]:
    results = []
    for t in t_values:
        log_prod = 0.0
        for p in prime_range(2, N+1):
            p_f = float(p)
            mod_sq = 1 + 1/p_f - 2/np.sqrt(p_f) * np.cos(t * np.log(p_f))
            if mod_sq > 1e-30:
                log_prod -= 0.5 * np.log(mod_sq)  # -1/2 log|1-p^-s|^2 = log|1-p^-s|^{-1}
        results.append(np.exp(log_prod))
    print(f"  {N:>6d} {results[0]:>14.4f} {results[1]:>14.4f} {results[2]:>14.4f} {results[3]:>14.4f}")

# ═══════════════════════════════════════════════════════════════════════
# §3 THE PHOTON EULER PRODUCT vs CUSPIDAL EULER PRODUCT
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 PHOTON vs CUSPIDAL: EULER PRODUCT MODULUS")
print("-" * 60)

# For the photon: L(E_2, s) = ζ(s)·ζ(s-1)
# Local factor: (1-p^{-s})^{-1}·(1-p^{1-s})^{-1}
# |local|^2 = 1/[(1+1/p-2cos(t log p)/√p)(1+p-2√p·cos(t log p))]

# For a cuspidal f: L(f, s) = Π_p (1-a_p·p^{-s}+p^{1-2s})^{-1}
# |local|^2 = 1/|1-a_p/√p·e^{-it log p}+e^{-2it log p}|^2

# Get actual cuspidal eigenvalues from Brandt
BM = BrandtModule(167)

# Get the T_2 eigenvalues
B2 = BM.hecke_matrix(2)
B2_mat = matrix(ZZ, 15, 15, lambda i,j: B2[i,j])
evs = sorted(B2_mat.change_ring(RDF).eigenvalues(), reverse=True)

# Pick one orbit-b eigenvalue (the top cuspidal)
a_cusp = float(evs[1])  # = 2.6393 (top orbit-b)

print(f"  Using top cuspidal eigenvalue a_2 = {a_cusp:.4f}")
print("  Photon: zeta(s)*zeta(s-1), local = (1-p^-s)^(-1)*(1-p^(1-s))^(-1)")
print("  Cuspidal: L(f,s), local = (1-a_p*p^-s+p^(1-2s))^(-1)")
print()

# At each prime, compute the actual Hecke eigenvalue from Brandt
print(f"  Cumulative log|Euler product| at t = gamma_1:")
print(f"  {'N':>6s} {'log|photon|':>14s} {'log|cusp|':>14s} {'diff':>10s}")
print("  " + "-" * 44)

t = gamma1

for N in [5, 10, 20, 50, 100]:
    log_photon = 0.0
    log_cusp = 0.0

    for p in prime_range(2, N+1):
        p_f = float(p)
        phase = t * np.log(p_f)
        u_re = np.cos(phase) / np.sqrt(p_f)
        u_im = -np.sin(phase) / np.sqrt(p_f)

        # Photon factor: |(1-p^{-s})(1-p^{1-s})|^{-1}
        # = |1 - u|^{-1} · |1 - p·u|^{-1} where u = p^{-s}
        mod1_sq = (1 - u_re)**2 + u_im**2  # |1 - u|^2
        mod2_sq = (1 - p_f*u_re)**2 + (p_f*u_im)**2  # |1 - p·u|^2
        log_photon -= 0.5 * (np.log(mod1_sq) + np.log(mod2_sq))

        # Cuspidal factor: |1 - a_p·u + p·u^2|^{-1}
        # Get a_p from Brandt
        try:
            T_p = BM.hecke_matrix(int(p))
            T_p_mat = matrix(ZZ, 15, 15, lambda i,j: T_p[i,j])
            evs_p = sorted(T_p_mat.change_ring(RDF).eigenvalues(), reverse=True)
            a_p = float(evs_p[1])  # top cuspidal
        except:
            a_p = 0.0

        # |1 - a_p·u + p·u^2|^2
        u2_re = u_re**2 - u_im**2  # Re(u^2)
        u2_im = 2*u_re*u_im  # Im(u^2)
        real_part = 1 - a_p*u_re + p_f*u2_re
        imag_part = a_p*u_im - p_f*u2_im  # note: -a_p·u has Im = a_p·u_im (u_im < 0)
        # Actually: 1 - a_p(u_re + i·u_im) + p(u2_re + i·u2_im)
        # Re = 1 - a_p·u_re + p·u2_re
        # Im = -a_p·u_im + p·u2_im
        imag_part = -a_p*u_im + p_f*u2_im
        mod_cusp_sq = real_part**2 + imag_part**2
        if mod_cusp_sq > 1e-30:
            log_cusp -= 0.5 * np.log(mod_cusp_sq)

    diff = log_photon - log_cusp
    print(f"  {N:>6d} {log_photon:>14.4f} {log_cusp:>14.4f} {diff:>10.4f}")

# ═══════════════════════════════════════════════════════════════════════
# §4 THE PHOTON/CUSPIDAL EULER RATIO AT MULTIPLE t VALUES
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 log|PHOTON/CUSPIDAL EULER PRODUCT| AT MULTIPLE t VALUES")
print("-" * 60)

print(f"  Primes up to N=100")
print(f"  {'t':>8s} {'log|photon|':>14s} {'log|cusp|':>14s} {'photon-cusp':>14s}")
print("  " + "-" * 54)

N = 100
for t in [0.1, 0.5, 1.0, 5.0, 10.0, gamma1, 21.022, 25.011, 50.0, 100.0]:
    log_photon = 0.0
    log_cusp = 0.0

    for p in prime_range(2, N+1):
        p_f = float(p)
        phase = t * np.log(p_f)
        u_re = np.cos(phase) / np.sqrt(p_f)
        u_im = -np.sin(phase) / np.sqrt(p_f)

        # Photon
        mod1_sq = (1 - u_re)**2 + u_im**2
        mod2_sq = (1 - p_f*u_re)**2 + (p_f*u_im)**2
        if mod1_sq > 1e-30 and mod2_sq > 1e-30:
            log_photon -= 0.5 * (np.log(mod1_sq) + np.log(mod2_sq))

        # Cuspidal (use a_p = 0 as baseline — the transparent/supersingular case)
        # This gives the MINIMUM cuspidal Euler product (no eigenvalue enhancement)
        mod_cusp_sq = (1 + p_f*(u_re**2 - u_im**2))**2 + (p_f*2*u_re*u_im)**2
        if mod_cusp_sq > 1e-30:
            log_cusp -= 0.5 * np.log(mod_cusp_sq)

    diff = log_photon - log_cusp
    marker = ""
    if abs(t - gamma1) < 0.01:
        marker = " <- gamma_1"
    elif abs(t - 21.022) < 0.01:
        marker = " <- gamma_2"
    print(f"  {t:>8.3f} {log_photon:>14.4f} {log_cusp:>14.4f} {diff:>14.4f}{marker}")

# ═══════════════════════════════════════════════════════════════════════
# §5 THE KEY RATIO: |ζ(1/2+it)|^2 / |L(f,1/2+it)|^2 PARTIAL
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 PARTIAL |zeta|^2 / |L(f)|^2 ON THE CRITICAL LINE")
print("-" * 60)

# The partial Euler product ratio measures how much the photon's
# L-function exceeds the cuspidal L-function at each point on Re(s)=1/2

print(f"  Ratio exp(2*(log|photon| - log|cusp|)) = |photon/cusp|^2")
print(f"  Primes up to N=50")
print()
print(f"  {'t':>8s} {'|phot/cusp|^2':>16s} {'> 1?':>6s}")
print("  " + "-" * 34)

N = 50
for t in np.linspace(0.1, 100, 40):
    log_ratio = 0.0

    for p in prime_range(2, N+1):
        p_f = float(p)
        phase = t * np.log(p_f)
        u_re = np.cos(phase) / np.sqrt(p_f)
        u_im = -np.sin(phase) / np.sqrt(p_f)

        # Photon |factor|^2
        mod1_sq = (1 - u_re)**2 + u_im**2
        mod2_sq = (1 - p_f*u_re)**2 + (p_f*u_im)**2

        # Cuspidal |factor|^2 (a_p = 0 baseline)
        u2_re = u_re**2 - u_im**2
        u2_im = 2*u_re*u_im
        mod_cusp_sq = (1 + p_f*u2_re)**2 + (p_f*u2_im)**2

        if mod1_sq > 1e-30 and mod2_sq > 1e-30 and mod_cusp_sq > 1e-30:
            log_ratio += np.log(mod_cusp_sq) - np.log(mod1_sq) - np.log(mod2_sq)

    ratio_sq = np.exp(log_ratio)
    above = "YES" if ratio_sq > 1 else "no"
    print(f"  {t:>8.2f} {ratio_sq:>16.6f} {above:>6s}")
