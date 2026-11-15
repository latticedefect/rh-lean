-- GENERATED statement from intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: LevelFour) :: RH.QiLevelFour.chi4_four
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean; laid out at the pin as module Plans.Nov11.LevelFour = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLevelFour_chi4_four
import Definitions.Def_U63_DedekindGaussian
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.QiLevelFour

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- `χ₋₄(4) = 0`. -/
@[blueprint "thm:rh-qilevelfour-chi4-four"]
theorem chi4_four : chi4 4 = 0 := by p2m_exact_reverting @P2MW.S_RH_QiLevelFour_chi4_four.solution

end

end RH.QiLevelFour
