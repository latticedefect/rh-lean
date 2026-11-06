-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.cheb3_values
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_cheb3_values
import Definitions.Def_RH_Lattice_ThermoCore
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- `cheb 3 0 = 3`, `cheb 3 1 = 7`, `cheb 3 2 = 47`, `cheb 3 3 = 2207`. -/
@[blueprint "thm:thermo47-cheb3-values"]
theorem cheb3_values : cheb 3 0 = 3 ∧ cheb 3 1 = 7 ∧ cheb 3 2 = 47 ∧ cheb 3 3 = 2207 := by p2m_exact_reverting @P2MW.S_Thermo47_cheb3_values.solution

end

end Thermo47
