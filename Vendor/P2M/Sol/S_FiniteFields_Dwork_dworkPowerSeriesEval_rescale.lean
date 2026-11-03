import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_ArtinHasse
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_FiniteFields_Dwork_dworkPowerSeriesEval_rescale -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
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
