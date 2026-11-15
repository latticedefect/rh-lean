-- GENERATED statement from intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/qi level five: LevelFive) :: RH.QiLevelFive.pfLevelK_five_of_magicW
-- (intake copy intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean; laid out at the pin as module Plans.Nov12.LevelFive = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLevelFive_pfLevelK_five_of_magicW
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_LevelFive
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.QiLevelFive

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- **A weighted certificate gives `PFLevelK 5`.** On a pole-free level-5 window `g = h/4 − h''` with `h` a level-5
window (`exists_Qpre`, `cosTransform_Q`); the photon term reads `π M₀² = 0` against `ĝ²`, the far cosines read `0`
against `ĥ²`, so `QK5 g = (1/π) ∫ ĥ² · lift ≥ 0`. Proof path: level 5 of the `ℚ(i)` ladder from a pointwise inequality. -/
@[blueprint "thm:rh-qilevelfive-pflevelk-five-of-magicw"]
theorem pfLevelK_five_of_magicW (C : MagicKW5) : PFLevelK 5 := by p2m_exact_reverting @P2MW.S_RH_QiLevelFive_pfLevelK_five_of_magicW.solution

end

end RH.QiLevelFive
