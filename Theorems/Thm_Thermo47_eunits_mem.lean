-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.eunits_mem
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_eunits_mem
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic

namespace Thermo47

section
open Real

/-- `z ∈ eunits` iff `enorm z = 1`. -/
@[blueprint "thm:thermo47-eunits-mem"]
theorem eunits_mem (z : ℤ × ℤ) : z ∈ eunits ↔ enorm z = 1 := by p2m_exact_reverting @P2MW.S_Thermo47_eunits_mem.solution

end

end Thermo47
