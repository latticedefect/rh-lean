-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: MyersPerry) :: RH.GluedGenus.d16Neighbours_rotationPlanes
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean; laid out at the pin as module Plans.Dec12.MyersPerry = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_d16Neighbours_rotationPlanes
import Definitions.Def_U64_Congruence691
import Definitions.Def_U64_MyersPerry
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range

namespace RH.GluedGenus

section
open Finset

/-- Rank 16: `d16Neighbours p = 1 + ⋯ + p¹⁴ + p^{rotationPlanes 16}` (`p⁷`). -/
@[blueprint "thm:rh-gluedgenus-d16neighbours-rotationplanes"]
theorem d16Neighbours_rotationPlanes (p : ℕ) :
    d16Neighbours p = ∑ j ∈ range 15, p ^ j + p ^ rotationPlanes 16 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_d16Neighbours_rotationPlanes.solution

end

end RH.GluedGenus
