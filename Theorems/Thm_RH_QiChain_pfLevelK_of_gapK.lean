-- GENERATED statement from intake/raw/plans_2026-11-11/qi_chain/QiChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi chain: QiChain) :: RH.QiChain.pfLevelK_of_gapK
-- (intake copy intake/raw/plans_2026-11-11/qi_chain/QiChain.lean; laid out at the pin as module Plans.Nov11.QiChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiChain_pfLevelK_of_gapK
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_QiChain
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.QiChain

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- A nonnegative gap gives positivity. -/
@[blueprint "thm:rh-qichain-pflevelk-of-gapk"]
theorem pfLevelK_of_gapK {x lam : ℝ} (hlam : 0 ≤ lam) (h : GapK x lam) : PFLevelK x := by p2m_exact_reverting @P2MW.S_RH_QiChain_pfLevelK_of_gapK.solution

end

end RH.QiChain
