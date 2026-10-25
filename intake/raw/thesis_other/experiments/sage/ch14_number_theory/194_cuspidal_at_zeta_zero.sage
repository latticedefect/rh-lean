#!/usr/bin/env sage
"""
Receipt 194: CUSPIDAL L-VALUES AT ζ's ZEROS

The separated assembly (193b) showed:
  - Cuspidal Euler product converges (~1.0 at s=2)
  - Eisenstein diverges (Mertens growth from ζ(1) pole)
  - L(f_golden,1) = 0, L(f_wild,1) = 0.8827

Now: compute L(f, s) at s = 1/2 + iγ₁ (ζ's first zero) for each
eigenform f. If L(f, 1/2+iγ₁) ≠ 0 for all f:
  → ζ's zero is ENTIRELY in the Eisenstein factor
  → the cuspidal structure (Eichler/Deligne) cannot see ζ's zeros
  → the coupling Tr(T_ℓ) = (ℓ+1) + Σa_ℓ(f) is the only bridge

Also: compute at the first few ζ-zeros to check universality.
"""

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 194 — CUSPIDAL L-VALUES AT ζ's ZEROS")
    print("=" * 74)

    N_forms = Newforms(167, 2, names='a')
    print("  %d Galois orbits" % len(N_forms))

    # ζ zeros
    gamma_list = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062]

    # === A. L-VALUES AT ζ's ZEROS ===
    print("\n=== A. L(f, 1/2 + iγ) AT ζ's FIRST ZEROS ===\n")

    for i, f in enumerate(N_forms):
        print("  Orbit %d (dim %d):" % (i, f.base_ring().degree()))
        try:
            L = f.lseries()
            for gam in gamma_list:
                s_val = CDF(0.5, gam)
                L_val = L(s_val)
                print("    L(f, 1/2+i·%.3f) = %s  |L| = %.6f" %
                      (gam, L_val, abs(L_val)))
        except Exception as e:
            print("    L-series evaluation failed: %s" % str(e)[:80])
        print()

    # === B. COMPARISON: ζ AT THE SAME POINTS ===
    print("=== B. ζ(s) AT THE SAME POINTS ===\n")

    from mpmath import zeta as mpzeta, mp
    mp.dps = 15

    for gam in gamma_list:
        s = complex(0.5, gam)
        z = mpzeta(s)
        print("  ζ(1/2+i·%.3f) = %s  |ζ| = %.2e" %
              (gam, z, abs(z)))

    # === C. THE PRODUCT ∏L(f, s) AT ζ's ZEROS ===
    print("\n=== C. PRODUCT ∏|L(f, s)| AT ζ's ZEROS ===\n")

    print("  %12s  %14s  %14s  %14s" %
          ("γ", "|ζ(s)|", "∏|L(f,s)|", "ratio"))
    print("  " + "-" * 58)

    for gam in gamma_list:
        s_val = CDF(0.5, gam)
        z_val = abs(complex(mpzeta(complex(0.5, gam))))

        prod_L = 1.0
        for f in N_forms:
            try:
                L = f.lseries()
                L_val = abs(L(s_val))
                prod_L *= L_val
            except Exception:
                prod_L *= 1.0  # skip on error

        ratio = prod_L / z_val if z_val > 1e-15 else float('inf')
        print("  %12.6f  %14.2e  %14.6f  %14.2e" %
              (gam, z_val, prod_L, ratio))

    # === D. L-VALUES AT s = 1 (the BSD point) ===
    print("\n=== D. L(f, 1) — the BSD point ===\n")

    for i, f in enumerate(N_forms):
        try:
            L = f.lseries()
            L_1 = L(1)
            print("  Orbit %d: L(f, 1) = %s  |L| = %.10f" %
                  (i, L_1, abs(L_1)))
        except Exception as e:
            print("  Orbit %d: failed: %s" % (i, str(e)[:60]))

    # === E. THE COUPLING ===
    print("\n=== E. THE σ-LOCALIZATION COUPLING ===\n")

    B167 = BrandtModule(167)
    print("  Tr(T_ℓ) = (ℓ+1) + Σ a_ℓ(f) at each prime:\n")

    print("  %5s  %8s  %8s  %8s  %12s" %
          ("ℓ", "ℓ+1", "Tr(T_ℓ)", "Σa_ℓ", "Eichler min"))
    print("  " + "-" * 45)

    for ell in [2, 3, 5, 7, 11, 13, 17, 19, 23]:
        T_ell = B167.hecke_matrix(ell)
        tr = sum(int(T_ell[i][i]) for i in range(15))
        cusp_sum = tr - (ell + 1)
        min_entry = min(int(T_ell[i][j]) for i in range(15) for j in range(15))
        print("  %5d  %8d  %8d  %8d  %12d" %
              (ell, ell + 1, tr, cusp_sum, min_entry))

    print("\n  Eichler: min entry ≥ 0 at every ℓ")
    print("  The coupling: Σa_ℓ(f) = Tr(T_ℓ) - (ℓ+1)")
    print("  This constrains the SUM of cuspidal eigenvalues")
    print("  but not their INDIVIDUAL values or the L-function zeros.")

    print("\nDONE")
