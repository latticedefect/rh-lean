-- GENERATED statement from intake/raw/plans_2026-11-01/paths/WeilHodge.lean@aff427f0 (whole file; commit aff427f0, RH as the Hodge-index form of photon-free positivity) :: RH.Paths.WeilHodge.rh_iff_weilHodgeIndex
-- (intake copy intake/raw/plans_2026-11-01/paths/WeilHodge.lean; laid out at the pin as module Plans.Nov01.WeilHodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit51 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_WeilHodge_rh_iff_weilHodgeIndex
import Definitions.Def_RH_Paths_WeilHodge
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Paths.WeilHodge

section
open RH.Thesis

/-- Mathlib's `RiemannHypothesis` holds if and only if `WeilHodgeIndex` holds. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — RH stated as the Hodge-index form of that door's hypothesis. -/
@[blueprint "thm:rh-paths-weilhodge-rh-iff-weilhodgeindex"]
theorem rh_iff_weilHodgeIndex : _root_.RiemannHypothesis ↔ WeilHodgeIndex := by p2m_exact_reverting @P2MW.S_RH_Paths_WeilHodge_rh_iff_weilHodgeIndex.solution

end

end RH.Paths.WeilHodge
