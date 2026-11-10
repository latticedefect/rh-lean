-- GENERATED statement from intake/raw/plans_2026-11-08/null_window/NullWindow.lean@a054f688 (lines 1-2651, 2663-2688; commit a054f688, the null-window route: the widening step at n from the absence of a critical null vector) :: RH.Connections.NullWindow.euler_lagrange
-- (intake copy intake/raw/plans_2026-11-08/null_window/NullWindow.lean; laid out at the pin as module Plans.Nov08.NullWindow = config preamble + lines 1-2651, 2663-2688 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit53 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_NullWindow_euler_lagrange
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Connections.NullWindow

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction
variable {y : ℝ} {g h : ℝ → ℝ}

/-- If `weilForm x` is nonnegative on pole-free windows of level `y` and a pole-free window `g*` of level `y` has `weilForm x g* = 0`, then `weilB x g* h = 0` for every pole-free window `h` of level `y`. Proof path: riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) — the null-window route on that door's hypothesis: a null window where the form is nonnegative is orthogonal, for the polarised form, to every pole-free window. -/
@[blueprint "thm:rh-connections-nullwindow-euler-lagrange"]
theorem euler_lagrange (x : ℝ) {gs : ℝ → ℝ} (hgs : IsWindow y gs) (hgsM : poleMoment gs = 0)
    (hpos : ∀ g, IsWindow y g → poleMoment g = 0 → 0 ≤ weilForm x g) (hnull : weilForm x gs = 0)
    {h : ℝ → ℝ} (hh : IsWindow y h) (hhM : poleMoment h = 0) : weilB x gs h = 0 := by p2m_exact_reverting @P2MW.S_RH_Connections_NullWindow_euler_lagrange.solution

end

end RH.Connections.NullWindow
