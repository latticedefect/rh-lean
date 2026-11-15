-- GENERATED statement from intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: LevelFour) :: RH.QiLevelFour.QK_eq_spectral
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean; laid out at the pin as module Plans.Nov11.LevelFour = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLevelFour_QK_eq_spectral
import Definitions.Def_U63_LevelFour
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

namespace RH.QiLevelFour

noncomputable section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- On a pole-free level-4 window, `QK g = (1/π) ∫₀^∞ ĝ² K`. Proof path: the spectral form a certificate reads. -/
@[blueprint "thm:rh-qilevelfour-qk-eq-spectral"]
theorem QK_eq_spectral {g : ℝ → ℝ} (hg : IsWindow 4 g) (hM : poleMoment g = 0) :
    QK g = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * KQ τ := by p2m_exact_reverting @P2MW.S_RH_QiLevelFour_QK_eq_spectral.solution

end

end RH.QiLevelFour
