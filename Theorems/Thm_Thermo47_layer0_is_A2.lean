-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.layer0_is_A2
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_layer0_is_A2
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- The vector (a,b,-a-b) has coordinate sum 0 and norm $2(a^2+ab+b^2)$. -/
@[blueprint "thm:thermo47-layer0-is-a2"]
theorem layer0_is_A2 (a b : ℤ) : nrm (a, b, -a - b) = 2 * (a ^ 2 + a * b + b ^ 2) ∧ ssum (a, b, -a - b) = 0 := by p2m_exact_reverting @P2MW.S_Thermo47_layer0_is_A2.solution

end

end Thermo47
