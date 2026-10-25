#!/usr/bin/env sage
"""
Receipt 195: ANTICORRELATION TEST — on-line vs off-line

Receipt 194 found: |ζ| → 0 at its zeros while ∏|L(f)| → ∞.
The ratio ∏|L|/|ζ| = 10⁹ to 10¹⁴.

THE TEST: does this anticorrelation exist ONLY on the critical
line, or does it persist off-line?

At s = σ + iγ₁ for σ = 0.3, 0.4, 0.5, 0.6, 0.7, 0.8:
  - ζ(s): zero only at σ = 0.5
  - L(f, s): how do they behave?
  - The RATIO ∏|L|/|ζ|: does it peak at σ = 0.5?

If the anticorrelation PEAKS at σ = 1/2: the cuspidal blowup
is a response TO ζ's zero, mediated by the trace coupling.
If it's flat across σ: the blowup is not related to ζ's zero.
"""

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 195 — ANTICORRELATION: ON-LINE vs OFF-LINE")
    print("=" * 74)

    N_forms = Newforms(167, 2, names='a')
    gamma1 = 14.134725

    from mpmath import zeta as mpzeta, mp
    mp.dps = 20

    # === A. SWEEP σ AT FIXED t = γ₁ ===
    print("\n=== A. σ-SWEEP AT t = γ₁ = 14.135 ===\n")

    print("  %6s  %14s  %14s  %14s  %14s  %14s" %
          ("σ", "|ζ(s)|", "|L₀(s)|", "|L₁(s)|", "∏|L|", "∏|L|/|ζ|"))
    print("  " + "-" * 80)

    for sigma in [0.30, 0.35, 0.40, 0.45, 0.50, 0.55, 0.60, 0.65, 0.70, 0.80, 1.00]:
        s_val = CDF(sigma, gamma1)
        z_val = abs(complex(mpzeta(complex(sigma, gamma1))))

        L_vals = []
        for f in N_forms:
            try:
                L = f.lseries()
                lv = abs(L(s_val))
                L_vals.append(lv)
            except Exception:
                L_vals.append(1.0)

        prod_L = 1.0
        for lv in L_vals:
            prod_L *= lv

        ratio = prod_L / z_val if z_val > 1e-20 else float('inf')

        print("  %6.2f  %14.6e  %14.4f  %14.4f  %14.4f  %14.2e" %
              (sigma, z_val, L_vals[0], L_vals[1], prod_L, ratio))

    # === B. SAME AT γ₂ AND γ₃ ===
    print("\n=== B. σ-SWEEP AT γ₂ = 21.022 ===\n")

    gamma2 = 21.022040

    print("  %6s  %14s  %14s  %14s" %
          ("σ", "|ζ(s)|", "∏|L(f,s)|", "∏|L|/|ζ|"))
    print("  " + "-" * 52)

    for sigma in [0.30, 0.40, 0.50, 0.60, 0.70, 0.80]:
        s_val = CDF(sigma, gamma2)
        z_val = abs(complex(mpzeta(complex(sigma, gamma2))))

        prod_L = 1.0
        for f in N_forms:
            try:
                L = f.lseries()
                prod_L *= abs(L(s_val))
            except Exception:
                pass

        ratio = prod_L / z_val if z_val > 1e-20 else float('inf')
        print("  %6.2f  %14.6e  %14.4f  %14.2e" %
              (sigma, z_val, prod_L, ratio))

    # === C. THE FUNCTIONAL EQUATION CHECK ===
    print("\n=== C. σ vs 1−σ SYMMETRY (functional equation) ===\n")

    print("  %6s  %14s  %14s  %14s  %14s" %
          ("σ", "|ζ(σ+iγ₁)|", "|ζ((1-σ)+iγ₁)|", "∏|L(σ)|", "∏|L(1-σ)|"))
    print("  " + "-" * 66)

    for sigma in [0.3, 0.4, 0.5, 0.6, 0.7]:
        s1 = CDF(sigma, gamma1)
        s2 = CDF(1 - sigma, gamma1)
        z1 = abs(complex(mpzeta(complex(sigma, gamma1))))
        z2 = abs(complex(mpzeta(complex(1 - sigma, gamma1))))

        prod1 = 1.0
        prod2 = 1.0
        for f in N_forms:
            try:
                L = f.lseries()
                prod1 *= abs(L(s1))
                prod2 *= abs(L(s2))
            except Exception:
                pass

        print("  %6.2f  %14.6e  %14.6e  %14.4f  %14.4f" %
              (sigma, z1, z2, prod1, prod2))

    # === D. THE TRACE COUPLING AT THE ZERO ===
    print("\n=== D. DOES THE TRACE FORCE THE ANTICORRELATION? ===\n")

    # At each prime ℓ: a_ℓ(Eis) = ℓ+1, a_ℓ(cusp) = Σa_ℓ(f)
    # The Euler factor of ζ at s = 1/2+iγ₁: (1-ℓ^{-s})^{-1}
    # The Euler factor of L(f) at same s: (1-a_ℓ·ℓ^{-s}+ℓ^{1-2s})^{-1}
    # The trace: (ℓ+1) + Σa_ℓ = Tr(T_ℓ)

    B167 = BrandtModule(167)
    print("  At each prime ℓ, the local Euler factor contributions:\n")
    print("  %5s  %8s  %12s  %12s  %12s" %
          ("ℓ", "Tr(T_ℓ)", "|ζ_ℓ factor|", "|cusp factor|", "product"))
    print("  " + "-" * 52)

    import numpy as np

    s_c = complex(0.5, gamma1)
    for ell in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]:
        T_ell = np.array(B167.hecke_matrix(ell), dtype=float)
        tr = np.trace(T_ell)

        # Eisenstein factor |1/(1-ℓ^{-s})|² × |1/(1-ℓ^{1-s})|²
        u = complex(ell) ** (-s_c)
        eis = abs(1.0 / ((1 - u) * (1 - ell * u)))

        # Full det factor
        I15 = np.eye(15)
        M = I15 - T_ell * u + float(ell) * u**2 * I15
        full_det = abs(np.linalg.det(M))
        cusp_factor = full_det / abs((1-u) * (1-ell*u)) if abs((1-u)*(1-ell*u)) > 1e-30 else 0

        full_inv = 1.0 / full_det if full_det > 1e-30 else float('inf')

        print("  %5d  %8.0f  %12.4f  %12.4f  %12.4f" %
              (ell, tr, eis, 1.0/cusp_factor if cusp_factor > 1e-30 else 0, full_inv))

    print("\nDONE")
