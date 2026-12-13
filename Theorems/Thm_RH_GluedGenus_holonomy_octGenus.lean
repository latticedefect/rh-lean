-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: OctGenus) :: RH.GluedGenus.holonomy_octGenus
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean; laid out at the pin as module Plans.Dec12.OctGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_holonomy_octGenus
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_OctGenus

namespace RH.GluedGenus

section

/-- **Every eigen-system of the octonion genus, shifted by one, is a 7-dimensional Galois holonomy.** If `f` is an
eigenvector of the gluing with eigenvalues `a`, then `p ↦ a p + 1` is the Frobenius trace system of a continuous
7-dimensional `ℓ`-adic representation of `Gal(ℚ̄/ℚ)`. On the proof path it is `GlobalHolonomy` for `G₂` with the Satake
shift of a quasi-minuscule coweight (the zero weight of `V₇`), where `E8` (minuscule) needs none. -/
@[blueprint "thm:rh-gluedgenus-holonomy-octgenus"]
theorem holonomy_octGenus {f : octGenus.ι → ℚ} {a : ℕ → ℚ} (h : IsHeckeEigen octGenus f a) :
    HasGaloisRep 7 (fun p => a p + 1) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_holonomy_octGenus.solution

end

end RH.GluedGenus
