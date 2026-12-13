-- GENERATED statement from intake/raw/plans_2026-11-21/tower_doors/TowerDoors.lean@12354f5e3 (whole file; commit 12354f5e3, plans 2026-11-21/tower doors: TowerDoors) :: RH.TowerDoors.IcosianIwasawa.totalMass_eq
-- (intake copy intake/raw/plans_2026-11-21/tower_doors/TowerDoors.lean; laid out at the pin as module Plans.Nov21.TowerDoors = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TowerDoors_IcosianIwasawa_totalMass_eq
import Definitions.Def_U64_TowerDoors
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.TowerDoors

noncomputable section
open YangMills Filter Topology RH.BrandtLatch

open Classical in
/-- **The pages' mass grows as a power of `N𝔭`.** From the degeneracy maps: the total mass of page `n` is `N𝔭ⁿ` times that
of page 0. On the proof path: the Iwasawa growth of the tower's size, the part of the tower that is one structure. -/
@[blueprint "thm:rh-towerdoors-icosianiwasawa-totalmass-eq"]
theorem IcosianIwasawa.totalMass_eq {q : ℕ} (T : IcosianIwasawa q) (n : ℕ) :
    T.totalMass n = (T.normP : ℝ) ^ n * T.totalMass 0 := by p2m_exact_reverting @P2MW.S_RH_TowerDoors_IcosianIwasawa_totalMass_eq.solution

end

end RH.TowerDoors
