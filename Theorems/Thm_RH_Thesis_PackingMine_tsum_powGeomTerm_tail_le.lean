-- GENERATED statement from intake/raw/plans_2026-11-01/packing_mine/GeomTail.lean@fb0b6719 (whole file; commit fb0b6719, geometric ratio tail bounds (Apache-2.0 header kept)) :: RH.Thesis.PackingMine.tsum_powGeomTerm_tail_le
-- (intake copy intake/raw/plans_2026-11-01/packing_mine/GeomTail.lean; laid out at the pin as module Plans.Nov01.GeomTail = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PackingMine_tsum_powGeomTerm_tail_le
import Definitions.Def_RH_Lattice_GeomTail
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.PackingMine

noncomputable section
open scoped BigOperators Real

/-- If the ratio at N is below 1, the tail sum from N is at most the first term over 1 minus the ratio. -/
@[blueprint "thm:thesis-packingmine-tsum-powgeomterm-tail-le"]
theorem tsum_powGeomTerm_tail_le (q : ℝ) (k N : ℕ) (hq : 0 ≤ q)
    (hρ : powGeomRatio q k N < 1) :
    (∑' m : ℕ, powGeomTerm q k (N + m)) ≤ powGeomTerm q k N / (1 - powGeomRatio q k N) := by p2m_exact_reverting @P2MW.S_RH_Thesis_PackingMine_tsum_powGeomTerm_tail_le.solution

end

end RH.Thesis.PackingMine
