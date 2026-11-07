-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Theta.lean@029fda21 (whole file; commit 029fda21, finite theta-shell checks) :: Thermo47.leech_shells
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Theta.lean; laid out at the pin as module Plans.Oct31.ThermoTheta = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_leech_shells
import Definitions.Def_RH_Lattice_ThermoTheta

namespace Thermo47

section

/-- `65520 * (sig 11 n - τ(n)) = 691 * r_n` for n = 1, 2, 3, 4, with the Leech lattice shell counts `r_n = 0, 196560, 16773120, 398034000` and `τ(n) = 1, -24, 252, -1472`. -/
@[blueprint "thm:thermo47-leech-shells"]
theorem leech_shells :
    65520 * ((sig 11 1 : ℤ) - 1) = 0 * 691 ∧ 65520 * ((sig 11 2 : ℤ) + 24) = 196560 * 691 ∧
    65520 * ((sig 11 3 : ℤ) - 252) = 16773120 * 691 ∧ 65520 * ((sig 11 4 : ℤ) + 1472) = 398034000 * 691 := by p2m_exact_reverting @P2MW.S_Thermo47_leech_shells.solution

end

end Thermo47
