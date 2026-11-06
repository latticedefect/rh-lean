-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.enorm_mul
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_enorm_mul
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- `enorm (emul z w) = enorm z * enorm w` for `z w : ℤ × ℤ`. -/
@[blueprint "thm:thermo47-enorm-mul"]
theorem enorm_mul (z w : ℤ × ℤ) : enorm (emul z w) = enorm z * enorm w := by p2m_exact_reverting @P2MW.S_Thermo47_enorm_mul.solution

end

end Thermo47
