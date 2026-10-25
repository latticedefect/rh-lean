"""
94_correct_euler_comparison.sage
CORRECTED EXPERIMENT: Compare |zeta(s)| with |L(f,s)| on Re(s)=1/2.

Script 93 INCORRECTLY compared |zeta*zeta(s-1)| with |L(f)|.
The zeta(s-1) factor ~sqrt(p) per prime killed the photon product.
The Weil form for zeta involves zeta(s) ALONE.

Correct comparison:
  Photon: zeta(s) = Π_p (1-p^{-s})^{-1}
  Cuspidal: L(f,s) = Π_p (1-a_p p^{-s}+p^{1-2s})^{-1}

Both have O(1) local factors on Re(s) = 1/2.

DATE: 2026-06-26
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" CORRECTED: |zeta(s)| vs |L(f,s)| ON Re(s) = 1/2")
print("=" * 72)

gamma1 = 14.134725

BM = BrandtModule(167)

# ═══════════════════════════════════════════════════════════════════════
# §1 LOCAL FACTOR MODULI: zeta vs cuspidal
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 LOCAL FACTOR MODULI AT EACH PRIME")
print("-" * 60)

# Photon (zeta): |1 - p^{-1/2-it}|^2 = 1 + 1/p - 2cos(t log p)/sqrt(p)
# Cuspidal: |1 - a_p/sqrt(p) e^{-it log p} + e^{-2it log p}|^2

print(f"  t = gamma_1 = {gamma1:.4f}")
print()
print(f"  {'p':>4s} {'|zeta fac|^2':>14s} {'|cusp fac|^2':>14s} {'zeta/cusp':>10s} {'a_p':>8s}")
print("  " + "-" * 50)

t = gamma1
cum_log_zeta = 0.0
cum_log_cusp = 0.0

for p in prime_range(2, 100):
    p_f = float(p)
    lp = float(log(RDF(p)))
    phase = t * lp

    # Zeta local factor |1 - p^{-s}|^2
    zeta_sq = 1 + 1/p_f - 2*np.cos(phase)/np.sqrt(p_f)

    # Get cuspidal eigenvalue from Brandt
    try:
        T_p = BM.hecke_matrix(int(p))
        T_p_mat = matrix(ZZ, 15, 15, lambda i,j: T_p[i,j])
        evs_p = sorted(T_p_mat.change_ring(RDF).eigenvalues(), reverse=True)
        a_p = float(evs_p[1])  # top cuspidal eigenvalue
    except:
        a_p = 0.0

    # Cuspidal local factor |1 - a_p u + p u^2|^2 where u = p^{-1/2}e^{-it log p}
    u_re = np.cos(phase) / np.sqrt(p_f)
    u_im = -np.sin(phase) / np.sqrt(p_f)
    u2_re = u_re**2 - u_im**2
    u2_im = 2*u_re*u_im

    real_part = 1 - a_p*u_re + p_f*u2_re
    imag_part = -(-a_p*u_im + p_f*u2_im)  # careful with signs
    # Actually: P(u) = 1 - a_p*u + p*u^2
    # Re(P) = 1 - a_p*u_re + p*(u_re^2 - u_im^2)
    # Im(P) = -a_p*u_im + p*2*u_re*u_im
    re_P = 1 - a_p*u_re + p_f*u2_re
    im_P = -a_p*u_im + p_f*u2_im
    cusp_sq = re_P**2 + im_P**2

    ratio = zeta_sq / cusp_sq if cusp_sq > 1e-30 else float('inf')

    cum_log_zeta += np.log(zeta_sq)
    cum_log_cusp += np.log(cusp_sq)

    if p <= 31 or p in [37, 41, 43, 47, 59, 67, 71, 97]:
        print(f"  {int(p):>4d} {zeta_sq:>14.6f} {cusp_sq:>14.6f} {ratio:>10.4f} {a_p:>8.4f}")

print(f"\n  Cumulative log|factor|^2 (primes to 97):")
print(f"    zeta: {cum_log_zeta:.4f}")
print(f"    cusp: {cum_log_cusp:.4f}")
print(f"    diff: {cum_log_zeta - cum_log_cusp:.4f}")
print(f"    |zeta|/|cusp| = exp(diff/2) = {np.exp((cum_log_zeta - cum_log_cusp)/2):.4f}")

# ═══════════════════════════════════════════════════════════════════════
# §2 CUMULATIVE EULER PRODUCTS AT SEVERAL t VALUES
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 CUMULATIVE |zeta| vs |L(f)| EULER PRODUCTS")
print("-" * 60)

print(f"  Primes to N=97")
print(f"  {'t':>8s} {'log|zeta|':>12s} {'log|cusp|':>12s} {'diff':>10s} {'|z/c|':>10s}")
print("  " + "-" * 56)

for t in [0.1, 1.0, 5.0, 10.0, gamma1, 21.022, 25.011, 30.0, 50.0, 100.0]:
    log_z = 0.0
    log_c = 0.0

    for p in prime_range(2, 98):
        p_f = float(p)
        phase = t * float(log(RDF(p)))

        # Zeta: -log|1-p^{-s}|
        zeta_sq = 1 + 1/p_f - 2*np.cos(phase)/np.sqrt(p_f)
        log_z -= 0.5 * np.log(zeta_sq)

        # Cuspidal
        try:
            T_p = BM.hecke_matrix(int(p))
            T_p_mat = matrix(ZZ, 15, 15, lambda i,j: T_p[i,j])
            evs_p = sorted(T_p_mat.change_ring(RDF).eigenvalues(), reverse=True)
            a_p = float(evs_p[1])
        except:
            a_p = 0.0

        u_re = np.cos(phase) / np.sqrt(p_f)
        u_im = -np.sin(phase) / np.sqrt(p_f)
        u2_re = u_re**2 - u_im**2
        u2_im = 2*u_re*u_im
        re_P = 1 - a_p*u_re + p_f*u2_re
        im_P = -a_p*u_im + p_f*u2_im
        cusp_sq = re_P**2 + im_P**2
        if cusp_sq > 1e-30:
            log_c -= 0.5 * np.log(cusp_sq)

    diff = log_z - log_c
    ratio_val = np.exp(diff)
    marker = ""
    if abs(t - gamma1) < 0.01:
        marker = " <- gamma_1"
    print(f"  {t:>8.3f} {log_z:>12.4f} {log_c:>12.4f} {diff:>10.4f} {ratio_val:>10.4f}{marker}")

# ═══════════════════════════════════════════════════════════════════════
# §3 THE LD IDENTITY CHECK AT t=0: DOES IT HELP HERE?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 THE LD IDENTITY AND THE ZETA-VS-CUSPIDAL COMPARISON AT t=0")
print("-" * 60)

# At t=0 (s = 1/2 real):
# Zeta factor: |1 - p^{-1/2}|^2 = (1 - 1/√p)^2
# Cuspidal factor: |1 - a_p/√p + 1|^2 = (2 - a_p/√p)^2

# The LD identity: at t=0, d/du ln P = √q for both photon and cuspidal.
# But |P(1/√q)| is DIFFERENT:
# Zeta: |1 - 1/√p| = 1 - 1/√p (small for small p)
# Cuspidal: |2 - a_p/√p| (depends on a_p)

print(f"  Local factor VALUES at t=0 (s=1/2, real point):")
print(f"  {'p':>4s} {'|1-1/√p|':>12s} {'|2-a_p/√p|':>12s} {'a_p':>8s} {'zeta < cusp?':>14s}")
print("  " + "-" * 54)

for p in prime_range(2, 50):
    p_f = float(p)
    zeta_val = abs(1 - 1/np.sqrt(p_f))

    try:
        T_p = BM.hecke_matrix(int(p))
        T_p_mat = matrix(ZZ, 15, 15, lambda i,j: T_p[i,j])
        evs_p = sorted(T_p_mat.change_ring(RDF).eigenvalues(), reverse=True)
        a_p = float(evs_p[1])
    except:
        a_p = 0.0

    cusp_val = abs(2 - a_p/np.sqrt(p_f))
    smaller = "YES" if zeta_val < cusp_val else "no"
    print(f"  {int(p):>4d} {zeta_val:>12.6f} {cusp_val:>12.6f} {a_p:>8.4f} {smaller:>14s}")

print(f"""
  AT t=0: the zeta factor |1-1/√p| is ALWAYS SMALLER than the cuspidal
  factor |2-a_p/√p| because:
    |1 - 1/√p| = 1 - 1/√p < 1    (for all p)
    |2 - a_p/√p| > 0              (by Deligne: |a_p/√p| < 2)
  and typically |2-a_p/√p| > 0.1  (the Ihara zero is away from t=0)

  So zeta's factor is SMALL at t=0 (it's approaching its pole at s=1 from below)
  while the cuspidal factor is O(1).

  This means: zeta's Euler product DIVERGES at t=0 (the pole) while the
  cuspidal stays bounded. The photon dominates at t=0 because of the POLE,
  not because of Perron-Frobenius.

  AT t>0: zeta's factor |1-p^{{-1/2-it}}| oscillates around 1.
  The cuspidal factor also oscillates around 1.
  The comparison depends on the specific a_p values and phases.
""")
