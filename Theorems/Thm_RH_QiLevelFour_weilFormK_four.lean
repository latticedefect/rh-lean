-- GENERATED statement from intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: LevelFour) :: RH.QiLevelFour.weilFormK_four
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean; laid out at the pin as module Plans.Nov11.LevelFour = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLevelFour_weilFormK_four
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

/-- **Level 4.** On a level-4 window, `weilFormK 4 g = QK g`. Proof path: the target of a level-4 certificate. -/
@[blueprint "thm:rh-qilevelfour-weilformk-four"]
theorem weilFormK_four {g : ℝ → ℝ} (hg : IsWindow 4 g) : weilFormK 4 g = QK g := by p2m_exact_reverting @P2MW.S_RH_QiLevelFour_weilFormK_four.solution

end

end RH.QiLevelFour
