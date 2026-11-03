import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_Meromorphy
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_borelDwork_rationalityCriterion

open PowerSeries Finset
open scoped Polynomial
open FiniteFields.Dwork
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [CharZero K]

theorem FiniteFields.Dwork.borelDwork_rationalityCriterion {p : ℕ} (hp : p.Prime)
    (hpnorm : ((p : ℝ))⁻¹ ≤ ‖(p : K)‖) (hplt : ‖(p : K)‖ < 1)
    (F : ℚ⟦X⟧) (z : ℕ → ℤ) (hz : ∀ m, PowerSeries.coeff m F = (z m : ℚ))
    {C B : ℚ} (hB : 1 ≤ B) (hgrowth : ∀ m : ℕ, |PowerSeries.coeff m F| ≤ C * B ^ m)
    (hmero : IsPadicMeromorphic (PowerSeries.map (algebraMap ℚ K) F)) :
    IsRationalPowerSeries F := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_borelDwork_rationalityCriterion.solution
