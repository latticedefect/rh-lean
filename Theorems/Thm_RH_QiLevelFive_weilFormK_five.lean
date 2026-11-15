-- GENERATED statement from intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/qi level five: LevelFive) :: RH.QiLevelFive.weilFormK_five
-- (intake copy intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean; laid out at the pin as module Plans.Nov12.LevelFive = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLevelFive_weilFormK_five
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_LevelFive
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.QiLevelFive

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- **Level 5.** On a level-5 window, `weilFormK 5 g = QK5 g`. Proof path: the target of a level-5 certificate. -/
@[blueprint "thm:rh-qilevelfive-weilformk-five"]
theorem weilFormK_five {g : ℝ → ℝ} (hg : IsWindow 5 g) : weilFormK 5 g = QK5 g := by p2m_exact_reverting @P2MW.S_RH_QiLevelFive_weilFormK_five.solution

end

end RH.QiLevelFive
