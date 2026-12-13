-- GENERATED statement from intake/raw/plans_2026-11-21/tower_doors/TowerDoors.lean@12354f5e3 (whole file; commit 12354f5e3, plans 2026-11-21/tower doors: TowerDoors) :: RH.TowerDoors.familyPencil_nonneg
-- (intake copy intake/raw/plans_2026-11-21/tower_doors/TowerDoors.lean; laid out at the pin as module Plans.Nov21.TowerDoors = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TowerDoors_familyPencil_nonneg
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_TowerDoors
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.TowerDoors

noncomputable section
open YangMills Filter Topology RH.BrandtLatch

/-- Under the bound of Ramanujan the pencil is nonnegative on the vectors of mass zero. -/
@[blueprint "thm:rh-towerdoors-familypencil-nonneg"]
theorem familyPencil_nonneg {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (hram : F.Ramanujan) (u : ι → ℝ)
    (hu : ∑ i, F.mass i * u i = 0) : 0 ≤ familyPencil F u := by p2m_exact_reverting @P2MW.S_RH_TowerDoors_familyPencil_nonneg.solution

end

end RH.TowerDoors
