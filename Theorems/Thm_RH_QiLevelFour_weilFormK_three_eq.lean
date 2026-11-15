-- GENERATED statement from intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: LevelFour) :: RH.QiLevelFour.weilFormK_three_eq
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean; laid out at the pin as module Plans.Nov11.LevelFour = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLevelFour_weilFormK_three_eq
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_LevelFour
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.QiLevelFour

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- On a level-3 window, `weilFormK 3 g = QK g`: the same expression. -/
@[blueprint "thm:rh-qilevelfour-weilformk-three-eq"]
theorem weilFormK_three_eq {g : ℝ → ℝ} (hg : IsWindow 3 g) : weilFormK 3 g = QK g := by p2m_exact_reverting @P2MW.S_RH_QiLevelFour_weilFormK_three_eq.solution

end

end RH.QiLevelFour
