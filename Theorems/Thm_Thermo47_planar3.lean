-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.planar3
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_planar3
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For integer v, $3|v|^2-s^2=(x-y)^2+(y-z)^2+(z-x)^2$ where s is the coordinate sum. -/
@[blueprint "thm:thermo47-planar3"]
theorem planar3 (v : ℤ × ℤ × ℤ) :
    3 * nrm v - (ssum v) ^ 2 = (v.1 - v.2.1) ^ 2 + (v.2.1 - v.2.2) ^ 2 + (v.2.2 - v.1) ^ 2 := by p2m_exact_reverting @P2MW.S_Thermo47_planar3.solution

end

end Thermo47
