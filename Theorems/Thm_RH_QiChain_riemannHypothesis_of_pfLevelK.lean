-- GENERATED statement from intake/raw/plans_2026-11-11/qi_chain/QiChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi chain: QiChain) :: RH.QiChain.riemannHypothesis_of_pfLevelK
-- (intake copy intake/raw/plans_2026-11-11/qi_chain/QiChain.lean; laid out at the pin as module Plans.Nov11.QiChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiChain_riemannHypothesis_of_pfLevelK
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_QiChain
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.QiChain

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- **The `ℚ(i)` door.** `WeilCriterionK` and `PFLevelK` at every level give Mathlib's RH. Proof path: the route's door;
its open inputs are `WeilCriterionK` (classical) and the levels. -/
@[blueprint "thm:rh-qichain-riemannhypothesis-of-pflevelk"]
theorem riemannHypothesis_of_pfLevelK (hW : WeilCriterionK) (hPF : ∀ x : ℝ, 1 < x → PFLevelK x) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_QiChain_riemannHypothesis_of_pfLevelK.solution

end

end RH.QiChain
