-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: MyersPerry) :: RH.GluedGenus.e8Neighbours_rotationPlanes
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean; laid out at the pin as module Plans.Dec12.MyersPerry = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_e8Neighbours_rotationPlanes
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_MyersPerry
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range

namespace RH.GluedGenus

section
open Finset

/-- Rank 8: `e8Neighbours p = 1 + ⋯ + p⁶ + p^{rotationPlanes 8}` (`p³`). -/
@[blueprint "thm:rh-gluedgenus-e8neighbours-rotationplanes"]
theorem e8Neighbours_rotationPlanes (p : ℕ) :
    e8Neighbours p = ∑ j ∈ range 7, p ^ j + p ^ rotationPlanes 8 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_e8Neighbours_rotationPlanes.solution

end

end RH.GluedGenus
