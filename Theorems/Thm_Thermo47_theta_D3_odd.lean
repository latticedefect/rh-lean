-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.theta_D3_odd
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_theta_D3_odd
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- `(D3shell 1).card`, `(D3shell 3).card` and `(D3shell 5).card` are all 0. -/
@[blueprint "thm:thermo47-theta-d3-odd"]
theorem theta_D3_odd : (D3shell 1).card = 0 ∧ (D3shell 3).card = 0 ∧ (D3shell 5).card = 0 := by p2m_exact_reverting @P2MW.S_Thermo47_theta_D3_odd.solution

end

end Thermo47
