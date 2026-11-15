-- GENERATED statement from intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/eisenstein chain: EisensteinChain) :: RH.EisChain.riemannHypothesis_of_pfLevelE
-- (intake copy intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean; laid out at the pin as module Plans.Nov12.EisensteinChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisChain_riemannHypothesis_of_pfLevelE
import Definitions.Def_U63_EisensteinChain
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- **The `ℚ(√−3)` door.** `WeilCriterionE` and `PFLevelE` at every level give Mathlib's RH. Proof path: the route's door; its
open inputs are `WeilCriterionE` (classical) and the levels. -/
@[blueprint "thm:rh-eischain-riemannhypothesis-of-pflevele"]
theorem riemannHypothesis_of_pfLevelE (hW : WeilCriterionE) (hPF : ∀ x : ℝ, 1 < x → PFLevelE x) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_EisChain_riemannHypothesis_of_pfLevelE.solution

end

end RH.EisChain
