-- GENERATED statement from intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: LevelFour) :: RH.QiLevelFour.weilFormK_eq_QK
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean; laid out at the pin as module Plans.Nov11.LevelFour = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLevelFour_weilFormK_eq_QK
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_LevelFour
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.QiLevelFour

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- `weilFormK x g = QK g` whenever the `ℚ(i)` comb at `x` is `(log 2/√2) A_g(log 2)`. -/
@[blueprint "thm:rh-qilevelfour-weilformk-eq-qk"]
theorem weilFormK_eq_QK {x : ℝ} {g : ℝ → ℝ}
    (h : primeComb x g + primeCombChi x g = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2)) :
    weilFormK x g = QK g := by p2m_exact_reverting @P2MW.S_RH_QiLevelFour_weilFormK_eq_QK.solution

end

end RH.QiLevelFour
