-- GENERATED statement from intake/raw/plans_2026-10-31/connes_consani/Prolate.lean@fec890b (namespace RH.Thesis.CC.Prolate) :: RH.Thesis.CC.Prolate.prolateOp_expand
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Prolate.lean; laid out at the pin as module Plans.Oct31.Prolate = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Prolate_prolateOp_expand
import Definitions.Def_RH_Thesis_CC_Prolate
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.CC.Prolate

open MeasureTheory Real Complex

/-- Expanded form. -/
@[blueprint "thm:thesis-cc-prolate-prolateop-expand"]
theorem prolateOp_expand (l : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    prolateOp l f x = (((x ^ 2 - l ^ 2 : ℝ)) : ℂ) * deriv (deriv f) x + ((2 * x : ℝ) : ℂ) * deriv f x
      + (((2 * π * l * x) ^ 2 : ℝ) : ℂ) * f x := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Prolate_prolateOp_expand.solution

end RH.Thesis.CC.Prolate
