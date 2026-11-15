-- GENERATED statement from intake/raw/plans_2026-11-11/qi_chain/QiChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi chain: QiChain) :: RH.QiChain.thesisRH_of_pfLevelK
-- (intake copy intake/raw/plans_2026-11-11/qi_chain/QiChain.lean; laid out at the pin as module Plans.Nov11.QiChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiChain_thesisRH_of_pfLevelK
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_QiChain
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.QiChain

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- `WeilCriterionK` and `PFLevelK` at every level give the thesis RH. Proof path: the `ℚ(i)` door. -/
@[blueprint "thm:rh-qichain-thesisrh-of-pflevelk"]
theorem thesisRH_of_pfLevelK (hW : WeilCriterionK) (hPF : ∀ x : ℝ, 1 < x → PFLevelK x) :
    RH.Thesis.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_QiChain_thesisRH_of_pfLevelK.solution

end

end RH.QiChain
