#!/usr/bin/env sage
"""
Receipt 196: OFF-LINE ASYMMETRY TEST

If ζ had a zero at β ≠ 1/2, the pair (β, 1-β) creates TWO spikes
in ∏|L|/|ζ| at DIFFERENT heights (because the cuspidal exponential
is centered at σ=1/2). Does this asymmetry violate Eichler ≥ 0?

TEST:
  A. Verify the exponential profile ∏|L| = C·e^{α(1/2-σ)} at γ₁,γ₂
  B. At a HYPOTHETICAL off-line zero β+iγ₁: compute the Hasse-Weil
     determinant at s=β+iγ₁ and s=(1-β)+iγ₁ using the actual Brandt
     T_ℓ matrices. Check: is det(...) consistent with the Eichler
     constraint at BOTH points simultaneously?
  C. The asymmetry measure: |det(s=β)| / |det(s=1-β)| as β varies.
     At β=1/2: ratio = 1 (symmetric). At β≠1/2: ratio ≠ 1.
     Does the Eichler constraint force ratio = 1?
"""

import numpy as np

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 196 — OFF-LINE ASYMMETRY TEST")
    print("=" * 74)

    B167 = BrandtModule(167)
    dim = 15
    I15 = np.eye(dim)

    # Precompute T_ℓ
    primes_list = [p for p in prime_range(2, 100) if p != 167]
    T_matrices = {}
    for ell in primes_list:
        T_matrices[ell] = np.array(B167.hecke_matrix(ell), dtype=float)

    gamma1 = 14.134725

    def hasse_weil_det(s, primes_used):
        """Product of local det(I - T_ℓ u + ℓu²I) at u = ℓ^{-s}."""
        prod = complex(1, 0)
        for ell in primes_used:
            u = complex(ell) ** (-s)
            M = I15 - T_matrices[ell] * u + float(ell) * u**2 * I15
            prod *= np.linalg.det(M.astype(complex))
        return prod

    def eis_factor(s, ell):
        """Eisenstein local factor (1-ℓ^{-s})(1-ℓ^{1-s})."""
        u = complex(ell) ** (-s)
        return (1 - u) * (1 - ell * u)

    def cusp_factor(s, ell):
        """Cuspidal factor = full det / Eisenstein."""
        u = complex(ell) ** (-s)
        M = I15 - T_matrices[ell] * u + float(ell) * u**2 * I15
        full = np.linalg.det(M.astype(complex))
        eis = eis_factor(s, ell)
        return full / eis if abs(eis) > 1e-30 else complex(0)

    # === A. VERIFY EXPONENTIAL PROFILE ===
    print("\n=== A. EXPONENTIAL PROFILE OF CUSPIDAL PRODUCT ===\n")

    for gam_label, gam in [("γ₁=14.135", 14.134725), ("γ₂=21.022", 21.022040)]:
        print("  t = %s:" % gam_label)
        sigmas = [0.3, 0.35, 0.4, 0.45, 0.5, 0.55, 0.6, 0.65, 0.7]
        log_prods = []
        for sigma in sigmas:
            s = complex(sigma, gam)
            cusp_prod = complex(1, 0)
            for ell in primes_list[:20]:
                cusp_prod *= cusp_factor(s, ell)
            log_prods.append((sigma, np.log(abs(cusp_prod))))

        # Fit linear: ln|∏cusp| = a + b·σ
        ss = np.array([x[0] for x in log_prods])
        ll = np.array([x[1] for x in log_prods])
        b, a = np.polyfit(ss, ll, 1)
        center = -a / b if abs(b) > 1e-10 else 0
        residuals = ll - (a + b * ss)
        max_resid = np.max(np.abs(residuals))

        print("    ln|∏cusp| = %.4f + %.4f·σ" % (a, b))
        print("    rate α = %.4f, center σ₀ = %.4f" % (-b, -a/b if abs(b) > 1e-10 else 0))
        print("    max residual from linear fit: %.6f" % max_resid)
        print("    (perfect exponential if residual ≈ 0)\n")

    # === B. HASSE-WEIL AT β AND 1-β ===
    print("=== B. HASSE-WEIL DET AT s=β+iγ₁ AND s=(1-β)+iγ₁ ===\n")

    primes_20 = primes_list[:20]

    print("  %6s  %16s  %16s  %16s  %8s" %
          ("β", "|HW(β+iγ)|", "|HW((1-β)+iγ)|", "ratio", "symm?"))
    print("  " + "-" * 62)

    for beta in [0.30, 0.35, 0.40, 0.45, 0.50, 0.55, 0.60, 0.65, 0.70]:
        s1 = complex(beta, gamma1)
        s2 = complex(1 - beta, gamma1)
        hw1 = abs(hasse_weil_det(s1, primes_20))
        hw2 = abs(hasse_weil_det(s2, primes_20))
        ratio = hw1 / hw2 if hw2 > 1e-30 else float('inf')
        symm = "YES" if abs(ratio - 1) < 0.01 else "no"
        print("  %6.2f  %16.6e  %16.6e  %16.6f  %8s" %
              (beta, hw1, hw2, ratio, symm))

    # === C. EISENSTEIN vs CUSPIDAL ASYMMETRY ===
    print("\n=== C. SEPARATED ASYMMETRY: EIS AND CUSP AT β vs 1-β ===\n")

    print("  %6s  %14s  %14s  %14s  %14s" %
          ("β", "|Eis(β)|", "|Eis(1-β)|", "|Cusp(β)|", "|Cusp(1-β)|"))
    print("  " + "-" * 64)

    for beta in [0.30, 0.40, 0.50, 0.60, 0.70]:
        s1 = complex(beta, gamma1)
        s2 = complex(1 - beta, gamma1)

        eis1_prod = 1.0
        eis2_prod = 1.0
        cusp1_prod = complex(1, 0)
        cusp2_prod = complex(1, 0)

        for ell in primes_20:
            eis1_prod *= abs(eis_factor(s1, ell))
            eis2_prod *= abs(eis_factor(s2, ell))
            cusp1_prod *= cusp_factor(s1, ell)
            cusp2_prod *= cusp_factor(s2, ell)

        print("  %6.2f  %14.6e  %14.6e  %14.6e  %14.6e" %
              (beta, eis1_prod, eis2_prod, abs(cusp1_prod), abs(cusp2_prod)))

    # === D. THE ASYMMETRY RATIO AS A FUNCTION OF β ===
    print("\n=== D. ASYMMETRY RATIO |Cusp(β)|/|Cusp(1-β)| ===\n")

    print("  If this ratio = 1 only at β=1/2, and the Hasse-Weil functional")
    print("  equation forces it to equal 1 at any zero, then β=1/2 is forced.\n")

    print("  %6s  %14s  %14s  %14s" %
          ("β", "|Cusp(β)/Cusp(1-β)|", "ln ratio", "= α·(1-2β)?"))
    print("  " + "-" * 50)

    for beta in np.linspace(0.1, 0.9, 17):
        beta = float(beta)
        s1 = complex(beta, gamma1)
        s2 = complex(1 - beta, gamma1)

        cusp1 = complex(1, 0)
        cusp2 = complex(1, 0)
        for ell in primes_20:
            cusp1 *= cusp_factor(s1, ell)
            cusp2 *= cusp_factor(s2, ell)

        ratio = abs(cusp1) / abs(cusp2) if abs(cusp2) > 1e-30 else float('inf')
        ln_ratio = np.log(ratio) if ratio > 0 else 0
        # If exponential profile: ln ratio = α·(1-2β)
        alpha_pred = 12.85  # from section A
        pred = alpha_pred * (1 - 2*beta)

        print("  %6.3f  %14.6f  %14.4f  %14.4f" %
              (beta, ratio, ln_ratio, pred))

    print("\nDONE")
