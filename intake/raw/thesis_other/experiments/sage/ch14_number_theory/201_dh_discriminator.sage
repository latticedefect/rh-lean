#!/usr/bin/env sage
"""
Receipt 201: THE DAVENPORT-HEILBRONN DISCRIMINATOR

The critical test: does the quartet cost ratio R_N diverge for
the DH function (known off-line zeros, NO Euler product)?

If R_N diverges for DH too: the divergence is tautological
(property of partial sums, not of zeros). Receipt 200 doesn't prove RH.

If R_N behaves DIFFERENTLY for DH: the divergence IS seeing
the zero configuration. Receipt 200's chain closes.

DH: f(s) = Σ c_n n^{-s}, c_n 5-periodic: (1, β, -β, -1, 0)
where β = (√(10-2√5) - 2)/(√5 - 1).
Known off-line zeros at σ ≈ 0.809 + i·... (receipt 056a).
"""

import numpy as np
from mpmath import mp, mpf, mpc, sqrt as msqrt

mp.dps = 20

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 201 — THE DAVENPORT-HEILBRONN DISCRIMINATOR")
    print("=" * 74)

    # DH coefficients
    beta_dh = float((msqrt(10 - 2*msqrt(5)) - 2) / (msqrt(5) - 1))
    c_pattern = [0, 1, beta_dh, -beta_dh, -1, 0]  # c_n for n mod 5 = 1,2,3,4,0

    def c_dh(n):
        r = n % 5
        if r == 1: return 1.0
        if r == 2: return beta_dh
        if r == 3: return -beta_dh
        if r == 4: return -1.0
        return 0.0

    # Partial Dirichlet sum
    def f_N(s, N):
        return sum(c_dh(n) * complex(n) ** (-s) for n in range(1, N+1))

    # For comparison: ζ partial sum
    def zeta_N(s, N):
        return sum(complex(n) ** (-s) for n in range(1, N+1))

    gamma1 = 14.134725
    beta_test = 0.60

    # === A. QUARTET RATIO FOR ζ (partial Dirichlet sum, not Euler product) ===
    print("\n=== A. ζ PARTIAL SUM RATIO (Dirichlet, not Euler) ===\n")

    print("  %6s  %14s  %14s  %14s" %
          ("N", "log R_N(ζ)", "α(ζ)", "Δα"))
    print("  " + "-" * 50)

    prev_alpha_z = 0
    for N in [50, 100, 200, 500, 1000, 2000, 5000]:
        s_half = complex(0.5, gamma1)
        s_beta = complex(beta_test, gamma1)
        s_1mb = complex(1 - beta_test, gamma1)

        z_half = abs(zeta_N(s_half, N))
        z_beta = abs(zeta_N(s_beta, N))
        z_1mb = abs(zeta_N(s_1mb, N))

        if z_half > 1e-30:
            log_R = np.log(z_beta) + np.log(z_1mb) - 2 * np.log(z_half)
            alpha = log_R / (2 * (beta_test - 0.5))
        else:
            log_R = float('inf')
            alpha = float('inf')

        da = alpha - prev_alpha_z if prev_alpha_z != 0 else 0
        prev_alpha_z = alpha
        print("  %6d  %14.4f  %14.4f  %14.4f" % (N, log_R, alpha, da))

    # === B. QUARTET RATIO FOR DH (known off-line zeros) ===
    print("\n=== B. DH PARTIAL SUM RATIO (known off-line zeros) ===\n")

    # Use γ ≈ 0 first (DH has zeros near the real axis)
    # Actually, DH's first on-line zeros are at t ≈ 6.95, 10.26, ...
    # and off-line zeros at σ ≈ 0.809 ± 0.012
    # Let's test at the SAME γ₁ = 14.135 for comparison with ζ

    print("  %6s  %14s  %14s  %14s" %
          ("N", "log R_N(DH)", "α(DH)", "Δα"))
    print("  " + "-" * 50)

    prev_alpha_dh = 0
    for N in [50, 100, 200, 500, 1000, 2000, 5000]:
        s_half = complex(0.5, gamma1)
        s_beta = complex(beta_test, gamma1)
        s_1mb = complex(1 - beta_test, gamma1)

        dh_half = abs(f_N(s_half, N))
        dh_beta = abs(f_N(s_beta, N))
        dh_1mb = abs(f_N(s_1mb, N))

        if dh_half > 1e-30:
            log_R = np.log(dh_beta) + np.log(dh_1mb) - 2 * np.log(dh_half)
            alpha = log_R / (2 * (beta_test - 0.5))
        else:
            log_R = float('inf')
            alpha = float('inf')

        da = alpha - prev_alpha_dh if prev_alpha_dh != 0 else 0
        prev_alpha_dh = alpha
        print("  %6d  %14.4f  %14.4f  %14.4f" % (N, log_R, alpha, da))

    # === C. SIDE BY SIDE AT FIXED N ===
    print("\n=== C. SIDE BY SIDE: ζ vs DH AT N=2000, β=0.60 ===\n")

    N = 2000
    print("  %6s  %14s  %14s  %14s  %14s" %
          ("σ", "|ζ_N(s)|", "|DH_N(s)|", "ζ ratio", "DH ratio"))
    print("  " + "-" * 64)

    z_ref = abs(zeta_N(complex(0.5, gamma1), N))
    dh_ref = abs(f_N(complex(0.5, gamma1), N))

    for sigma in [0.3, 0.4, 0.5, 0.6, 0.7, 0.8]:
        s = complex(sigma, gamma1)
        zv = abs(zeta_N(s, N))
        dhv = abs(f_N(s, N))
        z_ratio = zv / z_ref if z_ref > 1e-30 else 0
        dh_ratio = dhv / dh_ref if dh_ref > 1e-30 else 0
        print("  %6.1f  %14.6f  %14.6f  %14.4f  %14.4f" %
              (sigma, zv, dhv, z_ratio, dh_ratio))

    # === D. THE CRITICAL COMPARISON AT AN OFF-LINE DH ZERO ===
    print("\n=== D. DH NEAR ITS OFF-LINE ZERO (σ ≈ 0.81) ===\n")

    # DH has off-line zeros near σ ≈ 0.809
    # Test the quartet ratio centered at β = 0.81 (near the off-line zero)
    beta_off = 0.81

    print("  Testing at β=%.2f (near DH's known off-line zero σ≈0.809)\n" %
          beta_off)

    print("  %6s  %14s  %14s" % ("N", "α(DH, β=.81)", "α(ζ, β=.81)"))
    print("  " + "-" * 36)

    for N in [100, 500, 1000, 2000, 5000]:
        s_half = complex(0.5, gamma1)
        s_beta = complex(beta_off, gamma1)
        s_1mb = complex(1 - beta_off, gamma1)

        # DH
        dh_half = abs(f_N(s_half, N))
        dh_beta = abs(f_N(s_beta, N))
        dh_1mb = abs(f_N(s_1mb, N))
        if dh_half > 1e-30 and dh_beta > 1e-30 and dh_1mb > 1e-30:
            log_R_dh = np.log(dh_beta) + np.log(dh_1mb) - 2 * np.log(dh_half)
            alpha_dh = log_R_dh / (2 * (beta_off - 0.5))
        else:
            alpha_dh = float('inf')

        # ζ
        z_half = abs(zeta_N(s_half, N))
        z_beta = abs(zeta_N(s_beta, N))
        z_1mb = abs(zeta_N(s_1mb, N))
        if z_half > 1e-30 and z_beta > 1e-30 and z_1mb > 1e-30:
            log_R_z = np.log(z_beta) + np.log(z_1mb) - 2 * np.log(z_half)
            alpha_z = log_R_z / (2 * (beta_off - 0.5))
        else:
            alpha_z = float('inf')

        print("  %6d  %14.4f  %14.4f" % (N, alpha_dh, alpha_z))

    print("\nDONE")
