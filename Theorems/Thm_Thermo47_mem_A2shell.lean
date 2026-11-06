-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.mem_A2shell
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_mem_A2shell
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic

namespace Thermo47

section
open Real

/-- For `n ≤ 13`, `p ∈ A2shell n` iff `Nhex p = n`. -/
@[blueprint "thm:thermo47-mem-a2shell"]
theorem mem_A2shell (n : ℤ) (hn : n ≤ 13) (p : ℤ × ℤ) : p ∈ A2shell n ↔ Nhex p = n := by p2m_exact_reverting @P2MW.S_Thermo47_mem_A2shell.solution

end

end Thermo47
