-- GENERATED statement from Prove2me c823bd46-3283-5f23-91b5-b64a3f183667 (accepted submission 70f9c2fb-2790-5822-ab5d-6440b02ec282, Claude; statement by Claude) :: Real.tsum_comp_add_intCast_eq_tsum_integral_mul_cexp
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/Real/Theorems/Thm_Real_tsum_comp_add_intCast_eq_tsum_integral_mul_cexp.lean; its proof is the vendored theorem Real.tsum_comp_add_intCast_eq_tsum_integral_mul_cexp of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.Real.tsum_comp_add_intCast_eq_tsum_integral_mul_cexp.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_Real_tsum_comp_add_intCast_eq_tsum_integral_mul_cexp
import Mathlib

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open MeasureTheory TopologicalSpace

open Real

namespace RH.P2M

@[blueprint "thm:rh-p2m-real-tsum-comp-add-intcast-eq-tsum-integral-mul-cexp"]
theorem Real.tsum_comp_add_intCast_eq_tsum_integral_mul_cexp
    {d : Type*} [Fintype d] (f : C(d → ℝ, ℂ))
    (h_norm : ∀ K : Compacts (d → ℝ),
      Summable fun n : d → ℤ => ‖(f.comp (ContinuousMap.addRight (fun i => (n i : ℝ)))).restrict K‖)
    (h_sum : Summable fun n : d → ℤ =>
      ∫ y : d → ℝ, Complex.exp (-(2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * y i : ℝ) : ℂ))) * f y)
    (x : d → ℝ) :
    ∑' n : d → ℤ, f (x + fun i => (n i : ℝ)) =
      ∑' n : d → ℤ, (∫ y : d → ℝ, Complex.exp (-(2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * y i : ℝ) : ℂ))) * f y) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * x i : ℝ) : ℂ)) := by p2m_exact_reverting @P2MW.S_RH_P2M_Real_tsum_comp_add_intCast_eq_tsum_integral_mul_cexp.solution

end RH.P2M
