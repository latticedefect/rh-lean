-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.ConnesVSQuad.Wire.rh_iff_weilPairing_nonneg
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_ConnesVSQuad_Wire_rh_iff_weilPairing_nonneg
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.ConnesVSQuad.Wire.rh_iff_weilPairing_nonneg`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.ConnesVSQuad.Wire.rh_iff_weilPairing_nonneg` to the root's statement. -/
@[blueprint "thm:rh-tieout-connesvsquad-wire-rh-iff-weilpairing-nonneg"]
theorem RH.TieOut.ConnesVSQuad.Wire.rh_iff_weilPairing_nonneg (h : RiemannHypothesis) :
    ∀ (n : ℕ),
      2 ≤ n →
        ∀ (g : ℝ → ℝ),
          RH.Thesis.IsWindow (↑n : ℝ) g →
            RH.Thesis.poleMoment g = 0 →
              0 ≤
                ((∫ (y : ℝ) in 0..Real.log (↑n : ℝ),
                      2 * Real.cosh (y / 2) *
                        (RH.ConnesVSQuad.convStar (fun (w : ℝ) => (↑(g w) : ℂ)) (fun (w : ℝ) => (↑(g w) : ℂ)) y +
                            RH.ConnesVSQuad.convStar (fun (w : ℝ) => (↑(g w) : ℂ)) (fun (w : ℝ) => (↑(g w) : ℂ))
                              (-y)).re) +
                    RH.ConnesVSQuad.archPair (Real.log (↑n : ℝ)) fun (y : ℝ) =>
                      (RH.ConnesVSQuad.convStar (fun (w : ℝ) => (↑(g w) : ℂ)) (fun (w : ℝ) => (↑(g w) : ℂ)) y +
                          RH.ConnesVSQuad.convStar (fun (w : ℝ) => (↑(g w) : ℂ)) (fun (w : ℝ) => (↑(g w) : ℂ))
                            (-y)).re) +
                  ∑ k ∈ Finset.Icc 1 (Nat.floor (α := ℝ) (↑n : ℝ)),
                    -HDiv.hDiv (α := ℝ) ((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k : ℝ) √(↑k : ℝ) *
                      (RH.ConnesVSQuad.convStar (fun (w : ℝ) => (↑(g w) : ℂ)) (fun (w : ℝ) => (↑(g w) : ℂ))
                            (Real.log (↑k : ℝ)) +
                          RH.ConnesVSQuad.convStar (fun (w : ℝ) => (↑(g w) : ℂ)) (fun (w : ℝ) => (↑(g w) : ℂ))
                            (-Real.log (↑k : ℝ))).re := by p2m_exact_reverting @P2MW.S_RH_TieOut_ConnesVSQuad_Wire_rh_iff_weilPairing_nonneg.solution

end
