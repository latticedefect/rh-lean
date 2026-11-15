-- GENERATED statement from intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/eisenstein chain: EisensteinChain) :: RH.EisChain.thesisRH_of_pfLevelE
-- (intake copy intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean; laid out at the pin as module Plans.Nov12.EisensteinChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisChain_thesisRH_of_pfLevelE
import Definitions.Def_U63_EisensteinChain
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- `WeilCriterionE` and `PFLevelE` at every level give the thesis RH. Proof path: the `ℚ(√−3)` door. -/
@[blueprint "thm:rh-eischain-thesisrh-of-pflevele"]
theorem thesisRH_of_pfLevelE (hW : WeilCriterionE) (hPF : ∀ x : ℝ, 1 < x → PFLevelE x) :
    RH.Thesis.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_EisChain_thesisRH_of_pfLevelE.solution

end

end RH.EisChain
