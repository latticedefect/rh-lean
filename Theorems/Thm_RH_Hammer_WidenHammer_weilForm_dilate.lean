-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenHammer.lean@c7492c41 (whole file; commit c7492c41, the dilation family: widen_core as a dilation step) :: RH.Plans.Hammer.WidenHammer.weilForm_dilate
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenHammer.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenHammer = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenHammer_weilForm_dilate
import Definitions.Def_RH_Thesis_Fib_Comb
import Definitions.Def_RH_Thesis_Fib_Moment
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs

namespace RH.Hammer.WidenHammer

section
open RH.Thesis RH.Thesis.Fib

/-- For `y` and `λ > 0`, `weilForm y (h(·/λ))` equals `2 (λ M_λ(h))² + (1/π) λ ∫₀^∞ ĥ(u)² k(u/λ) du - 2 λ combAt λ y h`, where `M_λ` is the moment at rate `λ`. Proof path: riemannHypothesis_of_widen_core (the widening step 0 ≤ weilForm n g for every integer n ≥ 2 with photon-free positivity at level n and every pole-free level-(n+1) window g implies RH) — the dilation reformulation: exact value of the Weil form of a stretched window h(·/λ). -/
@[blueprint "thm:rh-hammer-widenhammer-weilform-dilate"]
theorem weilForm_dilate (y : ℝ) (h : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) :
    weilForm y (fun w => h (w / lam)) =
      2 * (lam * moment lam h) ^ 2
      + (1 / Real.pi) * (lam * ∫ u in Set.Ioi (0:ℝ), cosTransform h u ^ 2 * archKernel (u / lam))
      - 2 * (lam * combAt lam y h) := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenHammer_weilForm_dilate.solution

end

end RH.Hammer.WidenHammer
