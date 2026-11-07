-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenTwo.lean@c7492c41 (whole file; commit c7492c41, the n = 2 kernel K2 and Weil's form at level 3) :: RH.Plans.Hammer.WidenTwo.widenCore_two_iff
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenTwo.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenTwo = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenTwo_widenCore_two_iff
import Definitions.Def_RH_Widen_WidenTwo
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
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

/-- `WidenCore 2` (nonnegativity of $W_2$ on level-3 windows with zero pole moment) holds iff $\int_0^\infty\hat g^2K_2\ge0$ for all such windows $g$. Proof path: riemannHypothesis_of_widen_core (the widening step 0 ≤ weilForm n g for every integer n ≥ 2 with photon-free positivity at level n and every pole-free level-(n+1) window g implies RH) — the case n = 2: recasts the n = 2 step as the sign of that Fourier integral: photon-free positivity at level 3 is equivalent to the integral being nonnegative. -/
@[blueprint "thm:rh-hammer-widentwo-widencore-two-iff"]
theorem widenCore_two_iff :
    RH.ConnectWeil.WidenCore 2 ↔ ∀ g : ℝ → ℝ, IsWindow 3 g → poleMoment g = 0 →
      0 ≤ ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * K2 τ := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenTwo_widenCore_two_iff.solution

end

end RH.Hammer.WidenTwo
