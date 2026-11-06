-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.theta_A2_zero
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_theta_A2_zero
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- `(A2shell n).card = 0` for `n = 2, 5, 6, 8`. -/
@[blueprint "thm:thermo47-theta-a2-zero"]
theorem theta_A2_zero : (A2shell 2).card = 0 ∧ (A2shell 5).card = 0 ∧ (A2shell 6).card = 0 ∧ (A2shell 8).card = 0 := by p2m_exact_reverting @P2MW.S_Thermo47_theta_A2_zero.solution

end

end Thermo47
