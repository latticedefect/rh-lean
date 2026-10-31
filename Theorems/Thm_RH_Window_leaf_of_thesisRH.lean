-- GENERATED statement from dag/plans/2026-10-30_window_doors.md@efba052 §1 :: RH.Window.leaf_of_thesisRH
-- (intake copy intake/raw/plans_2026-10-30/window_doors/Attempt.lean; laid out at the pin as module RHWindow.Attempt = config preamble + lines 4-41 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Window_leaf_of_thesisRH
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Window

/-- The thesis's RH gives our leaf exactly (`RH.zeta_ne_zero_of_half_lt_re`'s statement). -/
@[blueprint "thm:rh-window-leaf-of-thesisrh"]
theorem leaf_of_thesisRH (h : RH.Thesis.RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Window_leaf_of_thesisRH.solution

end RH.Window
