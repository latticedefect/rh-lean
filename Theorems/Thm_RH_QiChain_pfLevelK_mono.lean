-- GENERATED statement from intake/raw/plans_2026-11-11/qi_chain/QiChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi chain: QiChain) :: RH.QiChain.pfLevelK_mono
-- (intake copy intake/raw/plans_2026-11-11/qi_chain/QiChain.lean; laid out at the pin as module Plans.Nov11.QiChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiChain_pfLevelK_mono
import Definitions.Def_U63_DedekindGaussian
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.QiChain

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- `PFLevelK x` gives `PFLevelK y` for `1 < y ≤ x`. Proof path: the door needs the integer levels only. -/
@[blueprint "thm:rh-qichain-pflevelk-mono"]
theorem pfLevelK_mono {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) (h : PFLevelK x) : PFLevelK y := by p2m_exact_reverting @P2MW.S_RH_QiChain_pfLevelK_mono.solution

end

end RH.QiChain
