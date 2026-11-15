-- GENERATED statement from intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/qi level five: LevelFive) :: RH.QiLevelFive.QK_eq_spectral_gen
-- (intake copy intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean; laid out at the pin as module Plans.Nov12.LevelFive = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLevelFive_QK_eq_spectral_gen
import Definitions.Def_U63_LevelFour
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs

namespace RH.QiLevelFive

noncomputable section
open RH.Thesis MeasureTheory RH.QiLevelFour
open scoped ArithmeticFunction

/-- On a pole-free window of any level, `QK g = (1/π) ∫₀^∞ ĝ² KQ` (level 4's `QK_eq_spectral`, whose proof uses the level
only through lemmas that hold at every level). -/
@[blueprint "thm:rh-qilevelfive-qk-eq-spectral-gen"]
theorem QK_eq_spectral_gen {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) :
    QK g = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * KQ τ := by p2m_exact_reverting @P2MW.S_RH_QiLevelFive_QK_eq_spectral_gen.solution

end

end RH.QiLevelFive
