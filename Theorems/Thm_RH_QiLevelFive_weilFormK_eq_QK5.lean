-- GENERATED statement from intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/qi level five: LevelFive) :: RH.QiLevelFive.weilFormK_eq_QK5
-- (intake copy intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean; laid out at the pin as module Plans.Nov12.LevelFive = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLevelFive_weilFormK_eq_QK5
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_LevelFive
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.QiLevelFive

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- `weilFormK x g = QK5 g` whenever the `ℚ(i)` comb at `x` is the level-5 comb. -/
@[blueprint "thm:rh-qilevelfive-weilformk-eq-qk5"]
theorem weilFormK_eq_QK5 {x : ℝ} {g : ℝ → ℝ}
    (h : primeComb x g + primeCombChi x g
      = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2) + Real.log 2 / 2 * autocorr g (Real.log 4)) :
    weilFormK x g = QK5 g := by p2m_exact_reverting @P2MW.S_RH_QiLevelFive_weilFormK_eq_QK5.solution

end

end RH.QiLevelFive
