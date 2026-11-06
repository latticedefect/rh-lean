-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Theta.lean@029fda21 (whole file; commit 029fda21, finite theta-shell checks) :: Thermo47.sig_first
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Theta.lean; laid out at the pin as module Plans.Oct31.ThermoTheta = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_sig_first
import Definitions.Def_RH_Lattice_ThermoTheta

namespace Thermo47

section

/-- `sig 3 1 = 1`, `sig 3 2 = 9`, `sig 3 3 = 28` and `sig 7 2 = 129`. -/
@[blueprint "thm:thermo47-sig-first"]
theorem sig_first : sig 3 1 = 1 ∧ sig 3 2 = 9 ∧ sig 3 3 = 28 ∧ sig 7 2 = 129 := by p2m_exact_reverting @P2MW.S_Thermo47_sig_first.solution

end

end Thermo47
