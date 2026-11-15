-- GENERATED statement from intake/raw/plans_2026-11-11/qi_chain/QiChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi chain: QiChain) :: RH.QiChain.primeComb_three
-- (intake copy intake/raw/plans_2026-11-11/qi_chain/QiChain.lean; laid out at the pin as module Plans.Nov11.QiChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiChain_primeComb_three
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.QiChain

noncomputable section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- On a level-3 window, `ζ`'s comb is `(log 2 / √2) · A_g(log 2)`. Proof path: the level-3 identity. -/
@[blueprint "thm:rh-qichain-primecomb-three"]
theorem primeComb_three {g : ℝ → ℝ} (hg : IsWindow 3 g) :
    primeComb 3 g = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2) := by p2m_exact_reverting @P2MW.S_RH_QiChain_primeComb_three.solution

end

end RH.QiChain
