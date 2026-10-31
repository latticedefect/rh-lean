-- GENERATED statement from dag/plans/2026-10-30_window_doors.md@efba052 §1 :: RH.Window.zeta_ne_zero_of_definite_double
-- (intake copy intake/raw/plans_2026-10-30/window_doors/Attempt.lean; laid out at the pin as module RHWindow.Attempt = config preamble + lines 4-41 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Window_zeta_ne_zero_of_definite_double
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Window

/-- **What we think, as a door into the leaf.** If Weil's window form is a squared norm (a "definite double": a real
inner-product space `H` and maps `V x` from windows into `H`, `W_x(g) = ‖V x g‖²` at every level), then ζ has no zero
with real part `> 1/2`. -/
@[blueprint "thm:rh-window-zeta-ne-zero-of-definite-double"]
theorem zeta_ne_zero_of_definite_double (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℝ → (ℝ → ℝ) → H)
    (hV : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g →
      RH.Thesis.weilForm x g = ‖V x g‖ ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Window_zeta_ne_zero_of_definite_double.solution

end RH.Window
