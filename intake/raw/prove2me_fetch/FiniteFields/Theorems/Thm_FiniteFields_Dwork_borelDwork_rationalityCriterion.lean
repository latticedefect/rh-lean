import Mathlib
import Definitions.Def_FiniteFields_Dwork_Meromorphy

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
    IsRationalPowerSeries F := by sorry
