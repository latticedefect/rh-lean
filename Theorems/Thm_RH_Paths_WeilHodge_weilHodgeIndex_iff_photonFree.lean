-- GENERATED statement from intake/raw/plans_2026-11-01/paths/WeilHodge.lean@aff427f0 (whole file; commit aff427f0, RH as the Hodge-index form of photon-free positivity) :: RH.Paths.WeilHodge.weilHodgeIndex_iff_photonFree
-- (intake copy intake/raw/plans_2026-11-01/paths/WeilHodge.lean; laid out at the pin as module Plans.Nov01.WeilHodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit51 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_WeilHodge_weilHodgeIndex_iff_photonFree
import Definitions.Def_RH_Paths_WeilHodge
import Definitions.Def_RH_Thesis_PhotonFree

namespace RH.Paths.WeilHodge

section
open RH.Thesis

/-- `WeilHodgeIndex` holds if and only if photon-free positivity holds: `WeilHodgeIndex ↔ PhotonFree.PhotonFreePositivity`. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the hypothesis of that door in Hodge-index form: at every level `x > 1`, no window `g` with zero pole moment has `0 < -(weilForm x g)`. -/
@[blueprint "thm:rh-paths-weilhodge-weilhodgeindex-iff-photonfree"]
theorem weilHodgeIndex_iff_photonFree : WeilHodgeIndex ↔ PhotonFree.PhotonFreePositivity := by p2m_exact_reverting @P2MW.S_RH_Paths_WeilHodge_weilHodgeIndex_iff_photonFree.solution

end

end RH.Paths.WeilHodge
