-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.MoebiusDoor.nontrivialZero_one_sub
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean; laid out at the pin as module Plans.Nov01.MoebiusDoor = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_MoebiusDoor_nontrivialZero_one_sub
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.MoebiusDoor

noncomputable section
open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

/-- A nontrivial zero reflects to a nontrivial zero: `xi (1 - s) = xi s` and `Xi.xi_zero_iff`. -/
@[blueprint "thm:thesis-moebiusdoor-nontrivialzero-one-sub"]
theorem nontrivialZero_one_sub {s : ℂ} (hs : RH.Thesis.IsNontrivialZero s) :
    RH.Thesis.IsNontrivialZero (1 - s) := by p2m_exact_reverting @P2MW.S_RH_Thesis_MoebiusDoor_nontrivialZero_one_sub.solution

end

end RH.Thesis.MoebiusDoor
