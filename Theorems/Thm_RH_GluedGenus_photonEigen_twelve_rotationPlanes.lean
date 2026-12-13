-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: MyersPerry) :: RH.GluedGenus.photonEigen_twelve_rotationPlanes
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean; laid out at the pin as module Plans.Dec12.MyersPerry = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_photonEigen_twelve_rotationPlanes
import Definitions.Def_U64_Ladder
import Definitions.Def_U64_MyersPerry
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range

namespace RH.GluedGenus

section
open Finset

/-- Rank 24 (the Leech genus): the photon eigenvalue is `1 + ⋯ + p²² + p^{rotationPlanes 24}` (`p¹¹`). -/
@[blueprint "thm:rh-gluedgenus-photoneigen-twelve-rotationplanes"]
theorem photonEigen_twelve_rotationPlanes (p : ℕ) :
    photonEigen 12 p = ∑ j ∈ range 23, p ^ j + p ^ rotationPlanes 24 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_photonEigen_twelve_rotationPlanes.solution

end

end RH.GluedGenus
