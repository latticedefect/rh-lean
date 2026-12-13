-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.ZQSwitch.MagicMap.Wire.riemannHypothesis_of_poincare_ge_three.in0
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_ZQSwitch_MagicMap_Wire_riemannHypothesis_of_poincare_ge_three_in0
import Definitions.Def_MagicMap
import Definitions.Def_RH_Thesis_LevyEnergy
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `H` of the door `RH.ZQSwitch.MagicMap.Wire.riemannHypothesis_of_poincare_ge_three`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-zqswitch-magicmap-wire-riemannhypothesis-of-poincare-ge-three-in0"]
theorem RH.TieOut.Door.ZQSwitch.MagicMap.Wire.riemannHypothesis_of_poincare_ge_three.in0 (h : RiemannHypothesis) :
    ∀ (n : ℕ),
      3 ≤ n →
        RH.Thesis.Transfer.PFLevel (↑n : ℝ) →
          ∀ (g : ℝ → ℝ),
            RH.Thesis.IsWindow ((↑n : ℝ) + 1) g →
              RH.Thesis.poleMoment g = 0 →
                (-RH.ZQSwitch.MagicMap.rungMass n *
                    @MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
                      MeasureTheory.MeasureSpace.volume fun (w : ℝ) => g w ^ 2) ≤
                  RH.ZQSwitch.MagicMap.nearEnergy (Real.log ((↑n : ℝ) + 1)) g +
                    RH.Thesis.LevyEnergy.combEnergy (↑n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_ZQSwitch_MagicMap_Wire_riemannHypothesis_of_poincare_ge_three_in0.solution

end
