-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Theta.lean@029fda21 (whole file; commit 029fda21, finite theta-shell checks) :: Thermo47.e8_shells
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Theta.lean; laid out at the pin as module Plans.Oct31.ThermoTheta = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_e8_shells
import Definitions.Def_RH_Lattice_ThermoTheta

namespace Thermo47

section

/-- The E₈ theta series coefficients are 240σ3(n): 240, 2160, 6720 for n = 1, 2, 3. -/
@[blueprint "thm:thermo47-e8-shells"]
theorem e8_shells : 240 * sig 3 1 = 240 ∧ 240 * sig 3 2 = 2160 ∧ 240 * sig 3 3 = 6720 := by p2m_exact_reverting @P2MW.S_Thermo47_e8_shells.solution

end

end Thermo47
