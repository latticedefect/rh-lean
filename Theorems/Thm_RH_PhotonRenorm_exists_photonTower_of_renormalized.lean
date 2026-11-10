-- GENERATED statement from intake/raw/plans_2026-11-10/photon_doors/PhotonDoors.lean@9e7f1790 (whole file; commit 9e7f1790, the photon towers the two photon doors need: a renormalized tower and a symmetric level tower each give an eventually zero-free photon tower) :: RH.PhotonRenorm.exists_photonTower_of_renormalized
-- (intake copy intake/raw/plans_2026-11-10/photon_doors/PhotonDoors.lean; laid out at the pin as module Plans.Nov10.PhotonDoors = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit58 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhotonRenorm_exists_photonTower_of_renormalized
import Definitions.Def_RH_PhotonRenorm_RenormalizedTower
import Definitions.Def_RH_PhotonSector_PhotonTower
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.PhotonRenorm

section
open Filter Topology

/-- For a renormalized tower `T` whose regularized levels are eventually zero-free on every compact part of `Re s > 1/2` (`T.LocallyZeroFree`), there is a photon tower that is eventually zero-free on every compact part of `Re s > 1/2`. Proof path: the photon-tower door riemannHypothesis_of_photonTower (an eventually zero-free photon tower implies RH) — the tower that door needs, obtained by dividing the regularized levels by `E`; riemannHypothesis_of_renormalized is that door applied to it. -/
@[blueprint "thm:rh-photonrenorm-exists-photontower-of-renormalized"]
theorem exists_photonTower_of_renormalized (T : RH.PhotonRenorm.RenormalizedTower) (hzf : T.LocallyZeroFree) :
    ∃ P : RH.PhotonSector.PhotonTower, P.LocallyZeroFree := by p2m_exact_reverting @P2MW.S_RH_PhotonRenorm_exists_photonTower_of_renormalized.solution

end

end RH.PhotonRenorm
