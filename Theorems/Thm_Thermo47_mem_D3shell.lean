-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.mem_D3shell
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_mem_D3shell
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic

namespace Thermo47

section
open Real

/-- For `n ≤ 15`, `v ∈ D3shell n` iff `nrm v = n` and `ssum v` is even. -/
@[blueprint "thm:thermo47-mem-d3shell"]
theorem mem_D3shell (n : ℤ) (hn : n ≤ 15) (v : ℤ × ℤ × ℤ) :
    v ∈ D3shell n ↔ nrm v = n ∧ ssum v % 2 = 0 := by p2m_exact_reverting @P2MW.S_Thermo47_mem_D3shell.solution

end

end Thermo47
