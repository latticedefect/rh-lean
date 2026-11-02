-- GENERATED statement from intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean@63c5216e (whole file except lines 642-685, the Band namespace's pasted copy of BandHM's definitions; commit 63c5216e, the certified archimedean-kernel enclosure) :: RH.ArchEnclosure.archKernel_mono
-- (intake copy intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean; laid out at the pin as module Plans.Nov02.ArchEnclosure = config preamble + lines 1-641, 686-854 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ArchEnclosure_archKernel_mono
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ArchEnclosure

section
open RH.Thesis Filter Topology

/-- **`k` is increasing on `[0,∞)`.** -/
@[blueprint "thm:rh-archenclosure-archkernel-mono"]
theorem archKernel_mono {σ τ : ℝ} (h0 : 0 ≤ σ) (h : σ ≤ τ) : archKernel σ ≤ archKernel τ := by p2m_exact_reverting @P2MW.S_RH_ArchEnclosure_archKernel_mono.solution

end

end RH.ArchEnclosure
