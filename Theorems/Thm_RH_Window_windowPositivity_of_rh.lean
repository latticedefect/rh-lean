-- GENERATED statement from dag/plans/2026-10-30_window_doors.md@efba052 §1 :: RH.Window.windowPositivity_of_rh
-- (intake copy intake/raw/plans_2026-10-30/window_doors/Attempt.lean; laid out at the pin as module RHWindow.Attempt = config preamble + lines 4-41 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Window_windowPositivity_of_rh
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Data.Real.Basic

namespace RH.Window

/-- Tightness: RH gives window positivity at every level (the door's hypothesis is exactly RH). -/
@[blueprint "thm:rh-window-windowpositivity-of-rh"]
theorem windowPositivity_of_rh (h : RH.Thesis.RiemannHypothesis) :
    ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g → 0 ≤ RH.Thesis.weilForm x g := by p2m_exact_reverting @P2MW.S_RH_Window_windowPositivity_of_rh.solution

end RH.Window
