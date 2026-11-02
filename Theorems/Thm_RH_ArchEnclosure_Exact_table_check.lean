-- GENERATED statement from intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean@63c5216e (whole file except lines 642-685, the Band namespace's pasted copy of BandHM's definitions; commit 63c5216e, the certified archimedean-kernel enclosure) :: RH.ArchEnclosure.Exact.table_check
-- (intake copy intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean; laid out at the pin as module Plans.Nov02.ArchEnclosure = config preamble + lines 1-641, 686-854 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ArchEnclosure_Exact_table_check
import Definitions.Def_RH_ArchEnclosure_Exact
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ArchEnclosure.Exact

section
open Filter Topology

/-- the kernel-checked certificate: every table entry encloses the exact rational enclosure value. -/
@[blueprint "thm:rh-archenclosure-exact-table-check"]
theorem table_check :
    ∀ i < 46, loTab.getD i 0 ≤ lowerQ (i : ℚ) ∧ upperQ (i : ℚ) ≤ hiTab.getD i 0 := by p2m_exact_reverting @P2MW.S_RH_ArchEnclosure_Exact_table_check.solution

end

end RH.ArchEnclosure.Exact
