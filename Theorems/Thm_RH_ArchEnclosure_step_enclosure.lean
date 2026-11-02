-- GENERATED statement from intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean@63c5216e (whole file except lines 642-685, the Band namespace's pasted copy of BandHM's definitions; commit 63c5216e, the certified archimedean-kernel enclosure) :: RH.ArchEnclosure.step_enclosure
-- (intake copy intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean; laid out at the pin as module Plans.Nov02.ArchEnclosure = config preamble + lines 1-641, 686-854 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ArchEnclosure_step_enclosure
import Definitions.Def_RH_ArchEnclosure_Exact
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ArchEnclosure

section
open RH.Thesis Filter Topology

/-- **Unit-mesh step enclosure.** For `i < 45` and `τ ∈ [i, i+1]`:
`loTab i ≤ k τ - k 45 ≤ hiTab (i+1)` (12-decimal certified rational endpoints). -/
@[blueprint "thm:rh-archenclosure-step-enclosure"]
theorem step_enclosure (i : ℕ) (hi : i < 45) (τ : ℝ) (h1 : (i : ℝ) ≤ τ) (h2 : τ ≤ (i : ℝ) + 1) :
    ((Exact.loTab.getD i 0 : ℚ) : ℝ) ≤ archKernel τ - archKernel 45 ∧
    archKernel τ - archKernel 45 ≤ ((Exact.hiTab.getD (i + 1) 0 : ℚ) : ℝ) := by p2m_exact_reverting @P2MW.S_RH_ArchEnclosure_step_enclosure.solution

end

end RH.ArchEnclosure
