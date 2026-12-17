-- GENERATED statement from intake/raw/plans_2026-12-17/qi_wire/QiWire.lean@d8efcb22f (whole file; commit d8efcb22f, the Q(i) ladder at levels 5 and 6 in the DAG) :: RH.QiWire.pfLevelK_five
-- (intake copy intake/raw/plans_2026-12-17/qi_wire/QiWire.lean; laid out at the pin as module Plans.Dec17.QiWire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit68 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiWire_pfLevelK_five
import Definitions.Def_U63_DedekindGaussian
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.QiWire

noncomputable section
open RH.Plans.DedekindGaussian

/-- Photon-free positivity of the `ℚ(i)` form at level 5, `PFLevelK 5`. Proof path: level 5 of the `ℚ(i)` ladder, the
level that `riemannHypothesis_of_pfLevelK_ge_six` discharges besides level 4. -/
@[blueprint "thm:rh-qiwire-pflevelk-five"]
theorem pfLevelK_five : PFLevelK 5 := by p2m_exact_reverting @P2MW.S_RH_QiWire_pfLevelK_five.solution

end

end RH.QiWire
