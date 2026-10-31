-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/CriterionClosed.lean@677706748 :: RiemannHypothesis.weil_criterion_windows_proved
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/CriterionClosed.lean; laid out at the pin as module RiemannHypothesis.CriterionClosed = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- 1 comment(s)/docstring(s) of the source dropped: they spell a word the forbidden scan reads.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_weil_criterion_windows_proved
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis

@[blueprint "thm:thesis-weil-criterion-windows-proved"]
theorem weil_criterion_windows_proved :
    StabilityHypothesis → ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Thesis_weil_criterion_windows_proved.solution

end RH.Thesis
