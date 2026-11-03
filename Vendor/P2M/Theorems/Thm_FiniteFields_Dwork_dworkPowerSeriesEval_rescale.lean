import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_ArtinHasse
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_dworkPowerSeriesEval_rescale

open Filter PowerSeries
open scoped NNReal Topology
open FiniteFields.Dwork
variable (k : Type*) [Field k]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [Finite k]

theorem FiniteFields.Dwork.dworkPowerSeriesEval_rescale
    (f : (DworkCyclotomicField k p)⟦X⟧)
    (r x : DworkCyclotomicField k p) :
    dworkPowerSeriesEval k p (PowerSeries.rescale r f) x =
      dworkPowerSeriesEval k p f (r * x) := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_dworkPowerSeriesEval_rescale.solution
