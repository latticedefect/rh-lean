-- GENERATED statement from intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean@63c5216e (whole file except lines 642-685, the Band namespace's pasted copy of BandHM's definitions; commit 63c5216e, the certified archimedean-kernel enclosure) :: RH.ArchEnclosure.archKernel_enclosure_aux
-- (intake copy intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean; laid out at the pin as module Plans.Nov02.ArchEnclosure = config preamble + lines 1-641, 686-854 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ArchEnclosure_archKernel_enclosure_aux
import Definitions.Def_RH_ArchEnclosure
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ArchEnclosure

section
open RH.Thesis Filter Topology

/-- **Enclosure for every cut `N ≥ 5`**: `head_N(τ) + tailLo ≤ k(45) − k(τ) ≤ head_N(τ) + tailHi` for `τ ∈ [0,45]`. -/
@[blueprint "thm:rh-archenclosure-archkernel-enclosure-aux"]
theorem archKernel_enclosure_aux (N : ℕ) (hN : 5 ≤ N) (τ : ℝ) (h0 : 0 ≤ τ) (h45 : τ ≤ 45) :
    headE N τ + tailLo ((N : ℝ) - 19 / 4) uTop (vOf τ) ≤ archKernel 45 - archKernel τ ∧
    archKernel 45 - archKernel τ ≤ headE N τ + tailHi ((N : ℝ) - 19 / 4) uTop (vOf τ) := by p2m_exact_reverting @P2MW.S_RH_ArchEnclosure_archKernel_enclosure_aux.solution

end

end RH.ArchEnclosure
