-- GENERATED statement from dag/plans/2026-10-30_window_doors.md@efba052 §2 :: RH.Window.zeta_ne_zero_of_krein_double
-- (intake copy intake/raw/plans_2026-10-30/window_doors/Krein.lean; laid out at the pin as module RHWindow.Krein = config preamble + lines 6-71 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Window_zeta_ne_zero_of_krein_double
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

open RH.Thesis

/-- **Krein double.** Weil's window form is a difference of squares `‖A g‖² − ‖B g‖²` (a Krein space with fundamental
decomposition `H₊ ⊕ H₋`) whose negative part is a contraction of its positive part: `B = K ∘ A` with `‖K v‖ ≤ ‖v‖`. -/
@[blueprint "thm:rh-window-zeta-ne-zero-of-krein-double"]
theorem zeta_ne_zero_of_krein_double
    (Hp Hm : Type*) [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm]
    (A : ℝ → (ℝ → ℝ) → Hp) (K : ℝ → Hp → Hm)
    (hK : ∀ x : ℝ, 1 < x → ∀ v : Hp, ‖K x v‖ ≤ ‖v‖)
    (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖A x g‖ ^ 2 - ‖K x (A x g)‖ ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Window_zeta_ne_zero_of_krein_double.solution

end RH.Window
