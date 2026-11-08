-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenTwo.lean@c7492c41 (whole file; commit c7492c41, the n = 2 kernel K2 and Weil's form at level 3) :: RH.Plans.Hammer.WidenTwo.weilForm_two_fourier
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenTwo.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenTwo = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenTwo_weilForm_two_fourier
import Definitions.Def_RH_Widen_WidenTwo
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
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs

namespace RH.Hammer.WidenTwo

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- **The n = 2 rung, exactly, in Fourier form**: on a photon-free level-3 window,
`weilForm 2 g = (1/π) ∫₀^∞ ĝ(τ)² (k(τ) − √2 log 2 cos(τ log 2)) dτ`. -/
@[blueprint "thm:rh-hammer-widentwo-weilform-two-fourier"]
theorem weilForm_two_fourier {g : ℝ → ℝ} (hg : IsWindow 3 g) (hM : poleMoment g = 0) :
    weilForm 2 g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * K2 τ := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenTwo_weilForm_two_fourier.solution

end

end RH.Hammer.WidenTwo
