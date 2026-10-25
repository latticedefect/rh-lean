#!/usr/bin/env sage
"""
Receipt 193: THE ASSEMBLY — partial Hasse-Weil product on B₂(167)

∏_{ℓ≤X} det(I - T_ℓ·ℓ^{-s} + ℓ^{1-2s}·I)^{-1}

= ζ(s)·ζ(s-1) × ∏_f L(f,s) (the full Hasse-Weil zeta of X₀(167))

Track this product at:
  s = 2 (benign, convergent)
  s = 1/2 (on the critical line, t=0)
  s = 1/2 + i·14.134 (near ζ's first zero)

If the product converges and the ζ-zero EMERGES (product → 0 near γ₁),
the assembly works. The RATE of convergence → 0 measures C(S).
"""

import numpy as np
import json, os

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 193 — THE ASSEMBLY")
    print("=" * 74)

    B167 = BrandtModule(167)
    dim = 15

    # Precompute Hecke matrices
    primes_list = list(prime_range(2, 200))
    primes_list = [p for p in primes_list if p != 167]

    print("\n  Computing T_ℓ for %d primes..." % len(primes_list), flush=True)
    T_matrices = {}
    for ell in primes_list:
        T_matrices[ell] = np.array(B167.hecke_matrix(ell), dtype=float)
    print("  Done.\n")

    I15 = np.eye(dim)

    def local_det(ell, s):
        """det(I - T_ℓ·ℓ^{-s} + ℓ^{1-2s}·I) as complex number."""
        u = complex(ell) ** (-s)
        M = I15 - T_matrices[ell] * u + float(ell) * u**2 * I15
        # M is complex 15×15
        M_c = np.array(M, dtype=complex)
        return np.linalg.det(M_c)

    # === A. PRODUCT AT s = 2 (benign) ===
    print("=== A. PRODUCT AT s = 2 (should converge) ===\n")

    s = complex(2, 0)
    prod = complex(1, 0)
    print("  %5s  %5s  %20s  %20s" %
          ("ℓ", "|S|", "|product|", "log|product|"))
    print("  " + "-" * 55)

    for i, ell in enumerate(primes_list[:50]):
        det_val = local_det(ell, s)
        prod *= 1.0 / det_val
        if i < 10 or (i+1) % 10 == 0:
            print("  %5d  %5d  %20.10f  %20.6f" %
                  (ell, i+1, abs(prod), np.log(abs(prod))))

    # === B. PRODUCT ON THE CRITICAL LINE s = 1/2 ===
    print("\n=== B. PRODUCT AT s = 1/2 (critical line, t=0) ===\n")

    s = complex(0.5, 0)
    prod = complex(1, 0)
    print("  %5s  %5s  %20s  %20s" %
          ("ℓ", "|S|", "|product|", "log|product|"))
    print("  " + "-" * 55)

    for i, ell in enumerate(primes_list[:50]):
        det_val = local_det(ell, s)
        prod *= 1.0 / det_val
        if i < 10 or (i+1) % 10 == 0:
            print("  %5d  %5d  %20.6f  %20.6f" %
                  (ell, i+1, abs(prod), np.log(abs(prod))))

    # === C. PRODUCT NEAR ζ'S FIRST ZERO s = 1/2 + i·14.134 ===
    print("\n=== C. PRODUCT AT s = 1/2 + i·γ₁ (ζ's first zero) ===\n")

    gamma1 = 14.134725
    s = complex(0.5, gamma1)
    prod = complex(1, 0)
    print("  %5s  %5s  %20s  %20s  %12s" %
          ("ℓ", "|S|", "|product|", "log|product|", "arg/π"))
    print("  " + "-" * 65)

    for i, ell in enumerate(primes_list[:50]):
        det_val = local_det(ell, s)
        prod *= 1.0 / det_val
        arg = np.angle(prod) / np.pi
        if i < 15 or (i+1) % 10 == 0:
            print("  %5d  %5d  %20.6f  %20.6f  %12.4f" %
                  (ell, i+1, abs(prod), np.log(abs(prod)), arg))

    # === D. COMPARISON: s = 0.5 vs s = 0.6 vs s = 0.4 at t = γ₁ ===
    print("\n=== D. |product| AT σ=0.4, 0.5, 0.6 WITH t=γ₁ ===\n")

    print("  %5s  %5s  %14s  %14s  %14s" %
          ("ℓ", "|S|", "σ=0.4", "σ=0.5", "σ=0.6"))
    print("  " + "-" * 55)

    prod_04 = complex(1, 0)
    prod_05 = complex(1, 0)
    prod_06 = complex(1, 0)

    for i, ell in enumerate(primes_list[:50]):
        prod_04 *= 1.0 / local_det(ell, complex(0.4, gamma1))
        prod_05 *= 1.0 / local_det(ell, complex(0.5, gamma1))
        prod_06 *= 1.0 / local_det(ell, complex(0.6, gamma1))

        if i < 10 or (i+1) % 10 == 0:
            print("  %5d  %5d  %14.6f  %14.6f  %14.6f" %
                  (ell, i+1, abs(prod_04), abs(prod_05), abs(prod_06)))

    # === E. DOES THE ZERO EMERGE? ===
    print("\n=== E. ZERO EMERGENCE: |product| at s = 1/2+iγ₁ vs |S| ===\n")

    print("  If ζ(1/2+iγ₁) = 0, the product should → 0 as |S| → ∞")
    print("  (or → ∞ if ζ is in the denominator of the Hasse-Weil).\n")

    s = complex(0.5, gamma1)
    prod = complex(1, 0)
    trajectory = []
    for i, ell in enumerate(primes_list):
        det_val = local_det(ell, s)
        prod *= 1.0 / det_val
        trajectory.append(abs(prod))

    print("  |product| trajectory: %.4f → %.4f → %.4f → %.4f → %.4f" %
          (trajectory[0], trajectory[4], trajectory[9],
           trajectory[19] if len(trajectory) > 19 else 0,
           trajectory[len(trajectory)-1]))
    print("  Direction: %s" %
          ("GROWING" if trajectory[-1] > trajectory[0] else "SHRINKING"))

    print("\nDONE")
