-- GENERATED statement from intake/raw/plans_2026-11-01/packing_mine/GeomTail.lean@fb0b6719 (whole file; commit fb0b6719, geometric ratio tail bounds (Apache-2.0 header kept)) :: RH.Thesis.PackingMine.tsum_powGeomTerm_tail_le_two_mul
-- (intake copy intake/raw/plans_2026-11-01/packing_mine/GeomTail.lean; laid out at the pin as module Plans.Nov01.GeomTail = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PackingMine_tsum_powGeomTerm_tail_le_two_mul
import Definitions.Def_RH_Lattice_GeomTail
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.PackingMine

noncomputable section
open scoped BigOperators Real

/-- If the ratio at N is at most 1/2, the tail sum from N is at most twice the first term. -/
@[blueprint "thm:thesis-packingmine-tsum-powgeomterm-tail-le-two-mul"]
theorem tsum_powGeomTerm_tail_le_two_mul (q : ℝ) (k N : ℕ) (hq : 0 ≤ q)
    (hρ : powGeomRatio q k N ≤ (1 : ℝ) / 2) :
    (∑' m : ℕ, powGeomTerm q k (N + m)) ≤ 2 * powGeomTerm q k N := by p2m_exact_reverting @P2MW.S_RH_Thesis_PackingMine_tsum_powGeomTerm_tail_le_two_mul.solution

end

end RH.Thesis.PackingMine
