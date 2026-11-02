-- GENERATED statement from intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean@63c5216e (whole file except lines 642-685, the Band namespace's pasted copy of BandHM's definitions; commit 63c5216e, the certified archimedean-kernel enclosure) :: RH.ArchEnclosure.tail_enclosure
-- (intake copy intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean; laid out at the pin as module Plans.Nov02.ArchEnclosure = config preamble + lines 1-641, 686-854 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ArchEnclosure_tail_enclosure
import Definitions.Def_RH_ArchEnclosure
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ArchEnclosure

section
open Filter Topology

/-- **Tail enclosure.** For `N ≥ 5` and `0 ≤ v ≤ u`: `Σ_{i} e_{i+N}` is summable and lies in `[tailLo, tailHi]` (polynomials in `v`
of degree 4, rational coefficients from `Q₁..Q₄` at `s₀ = N − 19/4`). -/
@[blueprint "thm:rh-archenclosure-tail-enclosure"]
theorem tail_enclosure (N : ℕ) (hN : 5 ≤ N) (u v : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) :
    Summable (fun i : ℕ => eTerm u v (i + N)) ∧
    tailLo ((N : ℝ) - 19 / 4) u v ≤ ∑' i : ℕ, eTerm u v (i + N) ∧
    ∑' i : ℕ, eTerm u v (i + N) ≤ tailHi ((N : ℝ) - 19 / 4) u v := by p2m_exact_reverting @P2MW.S_RH_ArchEnclosure_tail_enclosure.solution

end

end RH.ArchEnclosure
