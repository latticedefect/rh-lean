-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Hammer.WidenTwo.widenCore_two_iff
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Hammer_WidenTwo_widenCore_two_iff
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Widen_WidenTwo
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
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Interval.Set.Defs

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Hammer.WidenTwo.widenCore_two_iff`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Stitch.TransferStep.widen_core_iff`. On the proof path it ties `RH.Hammer.WidenTwo.widenCore_two_iff` to the root's statement. -/
@[blueprint "thm:rh-tieout-hammer-widentwo-widencore-two-iff"]
theorem RH.TieOut.Hammer.WidenTwo.widenCore_two_iff (h : RiemannHypothesis) :
    ∀ (g : ℝ → ℝ),
      RH.Thesis.IsWindow 3 g →
        RH.Thesis.poleMoment g = 0 →
          0 ≤
            @MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
              (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Ioi 0)) fun (τ : ℝ) =>
              RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WidenTwo.K2 τ := by p2m_exact_reverting @P2MW.S_RH_TieOut_Hammer_WidenTwo_widenCore_two_iff.solution

end
