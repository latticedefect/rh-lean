-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenTwoQ.lean@c7492c41 (whole file; commit c7492c41, the n = 2 rung on photon-free level-3 windows) :: RH.Plans.Hammer.WidenTwoQ.rung_two_Q
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenTwoQ.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenTwoQ = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenTwoQ_rung_two_Q
import Definitions.Def_RH_Widen_WidenTwoQ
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
import Mathlib.Order.Interval.Set.Defs

namespace RH.Hammer.WidenTwoQ

section
open RH.Thesis MeasureTheory

/-- For a level-3 window `g` with zero pole moment there is a level-3 window `h` with `∫₀^∞ ĝ² K₂ = ∫₀^∞ ĥ² (τ² + 1/4)² K₂`. Proof path: riemannHypothesis_of_widen_core (the widening step 0 ≤ weilForm n g for every integer n ≥ 2 with photon-free positivity at level n and every pole-free level-(n+1) window g implies RH) — the case n = 2: removes the pole constraint: a pole-free level-3 g equals h/4 − h'', so the n = 2 integral equals ∫ ĥ² (τ² + 1/4)² K2 over all level-3 h. -/
@[blueprint "thm:rh-hammer-widentwoq-rung-two-q"]
theorem rung_two_Q {g : ℝ → ℝ} (hg : IsWindow 3 g) (hM : poleMoment g = 0) :
    ∃ h : ℝ → ℝ, IsWindow 3 h ∧
      ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * K2 τ
        = ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * K2 τ) := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenTwoQ_rung_two_Q.solution

end

end RH.Hammer.WidenTwoQ
