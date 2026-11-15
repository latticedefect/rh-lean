-- GENERATED statement from intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: LevelFour) :: RH.QiLevelFour.pfLevelK_four_iff
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean; laid out at the pin as module Plans.Nov11.LevelFour = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLevelFour_pfLevelK_four_iff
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

/-- **`PFLevelK 4` is `QK ≥ 0` on pole-free level-4 windows**, those supported in `[−log 2, log 2]`. Proof path: the
statement a level-4 certificate proves. -/
@[blueprint "thm:rh-qilevelfour-pflevelk-four-iff"]
theorem pfLevelK_four_iff :
    PFLevelK 4 ↔ ∀ g : ℝ → ℝ, IsWindow 4 g → poleMoment g = 0 → 0 ≤ QK g := by p2m_exact_reverting @P2MW.S_RH_QiLevelFour_pfLevelK_four_iff.solution

end

end RH.QiLevelFour
