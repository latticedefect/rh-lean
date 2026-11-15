-- GENERATED statement from intake/raw/plans_2026-11-11/qi_chain/QiChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi chain: QiChain) :: RH.QiChain.gapK_three
-- (intake copy intake/raw/plans_2026-11-11/qi_chain/QiChain.lean; laid out at the pin as module Plans.Nov11.QiChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiChain_gapK_three
import Definitions.Def_U63_QiChain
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

/-- **The gap at level 3**: `λ = (2 − √2) log 2 ≈ 0.406`. Proof path: the margin the first transfer step starts from. -/
@[blueprint "thm:rh-qichain-gapk-three"]
theorem gapK_three : GapK 3 ((2 - Real.sqrt 2) * Real.log 2) := by p2m_exact_reverting @P2MW.S_RH_QiChain_gapK_three.solution

end

end RH.QiChain
