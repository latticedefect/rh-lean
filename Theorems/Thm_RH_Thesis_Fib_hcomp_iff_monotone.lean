-- GENERATED statement from intake/raw/plans_2026-10-31/golden_kernel/HcompIff.lean@9f5eb57 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.hcomp_iff_monotone
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/HcompIff.lean; laid out at the pin as module Plans.Oct31.HcompIff = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Fib_hcomp_iff_monotone
import Definitions.Def_RH_Thesis_Fib_Comb
import Definitions.Def_RH_Thesis_Fib_Moment
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Interval.Set.Defs

namespace RH.Thesis.Fib

open RH.Thesis RH.Thesis.Fib MeasureTheory

@[blueprint "thm:thesis-fib-hcomp-iff-monotone"]
theorem hcomp_iff_monotone (x : ℝ) (h : ℝ → ℝ) :
    (moment 1 h ^ 2 - Real.goldenRatio * moment Real.goldenRatio h ^ 2
        + (1 / (2 * Real.pi)) * ((∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel u)
          - ∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel (u / Real.goldenRatio))
        ≤ combAt 1 x h - combAt Real.goldenRatio (x ^ Real.goldenRatio) h)
      ↔ weilForm x h ≤ weilForm (x ^ Real.goldenRatio) (fun w => h (w / Real.goldenRatio)) / Real.goldenRatio := by p2m_exact_reverting @P2MW.S_RH_Thesis_Fib_hcomp_iff_monotone.solution

end RH.Thesis.Fib
