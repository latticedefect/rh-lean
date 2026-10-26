-- GENERATED from prove2me/LanglandsTunnell.ArchBessel.sq_eq_sq_of_whittakerODE_pair_of_add_eq_mul_besselKernel_of_sub_eq_mul_besselKernel@596cc4fe-d918-50b3-8974-7af565d0ce1e
-- (P2M theorem bdc88c38-b005-51ad-8118-de2ae96d569d, its statement as the platform stores it: preamble + formal_statement; intake copy intake/raw/prove2me/bessel/LanglandsTunnell.ArchBessel.sq_eq_sq_of_whittakerODE_pair_of_add_eq_mul_besselKernel_of_sub_eq_mul_besselKernel.statement.lean)
-- statement stub of LanglandsTunnell.ArchBessel.sq_eq_sq_of_whittakerODE_pair_of_add_eq_mul_besselKernel_of_sub_eq_mul_besselKernel as RH.Bessel.ArchBessel.sq_eq_sq_of_whittakerODE_pair_of_add_eq_mul_besselKernel_of_sub_eq_mul_besselKernel (`by sorry`, as on the platform); `@[blueprint "thm:bessel-archbessel-sq-eq-sq-of-whittakerode-pair-of-add-eq-mul-besselkernel-of-sub-eq-mul-besselkernel"]` inserted.
-- The platform text verbatim except the renaming: namespace root `LanglandsTunnell` -> `RH.Bessel` (sub-namespaces kept); 2 declaration rename(s) (config `decl_renames`); module slugs follow the node ids.
-- Dropped: 4 `set_option` line(s) of the source (config `dropped_set_options`).
-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/unit6.json (gen.py --units unit6). Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_Bessel_ArchBessel_sq_eq_sq_of_whittakerODE_pair_of_add_eq_mul_besselKernel_of_sub_eq_mul_besselKernel
import Definitions.Def_RH_Bessel
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.MellinTransform

open RH.Bessel.ArchBessel

@[blueprint "thm:bessel-archbessel-sq-eq-sq-of-whittakerode-pair-of-add-eq-mul-besselkernel-of-sub-eq-mul-besselkernel"]
theorem RH.Bessel.ArchBessel.sq_eq_sq_of_whittakerODE_pair_of_add_eq_mul_besselKernel_of_sub_eq_mul_besselKernel
    (ν μ c C₀ C₁ : ℂ) (P Q : ℝ → ℂ)
    (hP : DifferentiableOn ℝ P (Set.Ioi 0)) (hP' : DifferentiableOn ℝ (deriv P) (Set.Ioi 0))
    (hPode : ∀ y : ℝ, 0 < y →
      (y : ℂ) ^ 2 * deriv (deriv P) y
        + (1 / 4 - ν ^ 2 + 2 * (Real.pi : ℂ) * c * (y : ℂ) - 4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2) * P y = 0)
    (hQ : DifferentiableOn ℝ Q (Set.Ioi 0)) (hQ' : DifferentiableOn ℝ (deriv Q) (Set.Ioi 0))
    (hQode : ∀ y : ℝ, 0 < y →
      (y : ℂ) ^ 2 * deriv (deriv Q) y
        + (1 / 4 - ν ^ 2 - 2 * (Real.pi : ℂ) * c * (y : ℂ) - 4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2) * Q y = 0)
    (hC₀ : C₀ ≠ 0) (hC₁ : C₁ ≠ 0)
    (hadd : ∀ y : ℝ, 0 < y → P y + Q y = C₀ * (y : ℂ) * besselKernel μ (2 * Real.pi * y))
    (hsub : ∀ y : ℝ, 0 < y → P y - Q y = C₁ * (y : ℂ) * besselKernel (μ + 1) (2 * Real.pi * y)) :
    (μ + 1 / 2) ^ 2 = ν ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Bessel_ArchBessel_sq_eq_sq_of_whittakerODE_pair_of_add_eq_mul_besselKernel_of_sub_eq_mul_besselKernel.solution
