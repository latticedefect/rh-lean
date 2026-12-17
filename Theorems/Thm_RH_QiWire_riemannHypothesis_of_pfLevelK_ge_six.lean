-- GENERATED statement from intake/raw/plans_2026-12-17/qi_wire/QiWire.lean@d8efcb22f (whole file; commit d8efcb22f, the Q(i) ladder at levels 5 and 6 in the DAG) :: RH.QiWire.riemannHypothesis_of_pfLevelK_ge_six
-- (intake copy intake/raw/plans_2026-12-17/qi_wire/QiWire.lean; laid out at the pin as module Plans.Dec17.QiWire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit68 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiWire_riemannHypothesis_of_pfLevelK_ge_six
import Definitions.Def_U63_DedekindGaussian
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.QiWire

noncomputable section
open RH.Plans.DedekindGaussian

/-- `PFLevelK n` at every integer `n ≥ 6` gives Mathlib's `RiemannHypothesis`. Proof path: the door
`RH.QiChain.riemannHypothesis_of_pfLevelK_ge_four` with `WeilCriterionK` (`RH.QiCriterion.weilCriterionK`), level 4
(`RH.QiCheck.pfLevelK_four`) and level 5 (`pfLevelK_five`) discharged; the open input of the `ℚ(i)` route is its
ladder from level 6. -/
@[blueprint "thm:rh-qiwire-riemannhypothesis-of-pflevelk-ge-six"]
theorem riemannHypothesis_of_pfLevelK_ge_six (hPF : ∀ n : ℕ, 6 ≤ n → PFLevelK n) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_QiWire_riemannHypothesis_of_pfLevelK_ge_six.solution

end

end RH.QiWire
