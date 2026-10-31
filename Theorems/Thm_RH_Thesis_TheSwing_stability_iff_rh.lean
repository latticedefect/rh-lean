-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/TheSwing.lean@677706748 :: RiemannHypothesis.TheSwing.stability_iff_rh
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/TheSwing.lean; laid out at the pin as module RiemannHypothesis.TheSwing = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_TheSwing_stability_iff_rh
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.TheSwing

open MeasureTheory Filter Topology FourierTransform

/-- **THE PRICE.** `StabilityHypothesis` is *exactly* the Riemann Hypothesis —
both directions are theorems of this tree, neither is a citation. Forward:
`weil_criterion_windows_proved` (the annihilator knife). Backward:
`stability_of_rh` (the proved explicit formula). -/
@[blueprint "thm:thesis-theswing-stability-iff-rh"]
theorem stability_iff_rh : StabilityHypothesis ↔ RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Thesis_TheSwing_stability_iff_rh.solution

end RH.Thesis.TheSwing
