-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenHammer.lean@c7492c41 (whole file; commit c7492c41, the dilation family: widen_core as a dilation step) :: RH.Plans.Hammer.WidenHammer.weilForm_step_eq
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenHammer.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenHammer = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenHammer_weilForm_step_eq
import Definitions.Def_RH_Thesis_Fib_Comb
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

/-- `widen_core` through dilation by `λ = log(n+1)/log n`: a level-`(n+1)` photon-free window `g` is `h(·/λ)` with
`h = g(λ·)` a level-`n` window, and `weilForm n g` is `λ` times the stretched form of `h`. -/
@[blueprint "thm:rh-hammer-widenhammer-weilform-step-eq"]
theorem weilForm_step_eq (n : ℕ) (hn : 2 ≤ n) (g : ℝ → ℝ) (hg : IsWindow ((n : ℝ) + 1) g) (hM : poleMoment g = 0) :
    let lam := Real.log ((n : ℝ) + 1) / Real.log n
    weilForm (n : ℝ) g =
      lam * ((1 / Real.pi) * (∫ u in Set.Ioi (0:ℝ), cosTransform (fun w => g (lam * w)) u ^ 2 * archKernel (u / lam))
             - 2 * combAt lam ((n : ℝ) + 1) (fun w => g (lam * w))) := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenHammer_weilForm_step_eq.solution

end

end RH.Hammer.WidenHammer
