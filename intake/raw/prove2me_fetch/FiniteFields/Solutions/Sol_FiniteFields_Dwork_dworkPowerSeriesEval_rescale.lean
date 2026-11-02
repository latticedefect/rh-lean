import Mathlib
import Definitions.Def_FiniteFields_Dwork_ArtinHasse
open Filter PowerSeries
open scoped NNReal Topology
open FiniteFields.Dwork
variable (k : Type*) [Field k]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [Finite k]
theorem solution
    (f : (DworkCyclotomicField k p)⟦X⟧)
    (r x : DworkCyclotomicField k p) :
    dworkPowerSeriesEval k p (PowerSeries.rescale r f) x =
      dworkPowerSeriesEval k p f (r * x) := by
  unfold dworkPowerSeriesEval
  apply tsum_congr
  intro n
  rw [PowerSeries.coeff_rescale, mul_pow]
  ring
