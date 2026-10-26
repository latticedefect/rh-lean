-- GENERATED from prove2me/LanglandsTunnell.ArchBessel.besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div@5bdf623f-0977-56d1-b6ae-d82c3a7092eb
-- (P2M theorem 998822f7-e489-5cee-a98a-121a2ba2ed03, its statement as the platform stores it: preamble + formal_statement; intake copy intake/raw/prove2me/bessel/LanglandsTunnell.ArchBessel.besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div.statement.lean)
-- statement stub of LanglandsTunnell.ArchBessel.besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div as RH.Bessel.ArchBessel.besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div (`by sorry`, as on the platform); `@[blueprint "thm:bessel-archbessel-besselkernel-eq-cpow-mul-integral-exp-neg-sub-sq-div"]` inserted.
-- The platform text verbatim except the renaming: namespace root `LanglandsTunnell` -> `RH.Bessel` (sub-namespaces kept); 2 declaration rename(s) (config `decl_renames`); module slugs follow the node ids.
-- Dropped: 4 `set_option` line(s) of the source (config `dropped_set_options`).
-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/unit6.json (gen.py --units unit6). Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_Bessel_ArchBessel_besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div
import Definitions.Def_RH_Bessel
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

open MeasureTheory Set RH.Bessel.ArchBessel

@[blueprint "thm:bessel-archbessel-besselkernel-eq-cpow-mul-integral-exp-neg-sub-sq-div"]
theorem RH.Bessel.ArchBessel.besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div
    (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    besselKernel ν x =
      (((2 / x : ℝ)) : ℂ) ^ ν *
        ∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-(τ + x ^ 2 / (4 * τ))) : ℂ) * ((τ : ℂ) ^ (ν - 1)) := by p2m_exact_reverting @P2MW.S_RH_Bessel_ArchBessel_besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div.solution
