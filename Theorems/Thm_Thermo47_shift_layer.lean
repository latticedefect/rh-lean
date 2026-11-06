-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.shift_layer
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_shift_layer
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- Adding (2,2,2) raises the coordinate sum by 6 and leaves $3|v|^2-s^2$ unchanged. -/
@[blueprint "thm:thermo47-shift-layer"]
theorem shift_layer (v : ℤ × ℤ × ℤ) :
    ssum (v.1 + 2, v.2.1 + 2, v.2.2 + 2) = ssum v + 6 ∧
    3 * nrm (v.1 + 2, v.2.1 + 2, v.2.2 + 2) - (ssum (v.1 + 2, v.2.1 + 2, v.2.2 + 2)) ^ 2 = 3 * nrm v - (ssum v) ^ 2 := by p2m_exact_reverting @P2MW.S_Thermo47_shift_layer.solution

end

end Thermo47
