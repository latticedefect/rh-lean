-- GENERATED statement from intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/qi level five: LevelFive) :: RH.QiLevelFive.primeCombK_five
-- (intake copy intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean; laid out at the pin as module Plans.Nov12.LevelFive = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLevelFive_primeCombK_five
import Definitions.Def_U63_DedekindGaussian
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

/-- On a level-5 window the `ℚ(i)` comb is `(log 2/√2) A_g(log 2) + (log 2/2) A_g(log 4)`: the prime 3 cancels (inert),
the prime power 4 enters with weight `log 2`, the split prime 5 sits at the window edge. Proof path: the prime terms of
level 5 of the `ℚ(i)` ladder. -/
@[blueprint "thm:rh-qilevelfive-primecombk-five"]
theorem primeCombK_five {g : ℝ → ℝ} (hg : IsWindow 5 g) :
    primeComb 5 g + primeCombChi 5 g
      = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2) + Real.log 2 / 2 * autocorr g (Real.log 4) := by p2m_exact_reverting @P2MW.S_RH_QiLevelFive_primeCombK_five.solution

end

end RH.QiLevelFive
