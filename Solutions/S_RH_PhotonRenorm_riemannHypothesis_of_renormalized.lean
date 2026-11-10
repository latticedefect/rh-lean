-- DAG composition, not generated from a source: two frozen statements applied to each other.
-- RH.PhotonRenorm.exists_photonTower_of_renormalized gives, from a renormalized tower with eventually zero-free
-- regularized levels, a photon tower that is eventually zero-free; RH.PhotonSector.riemannHypothesis_of_photonTower
-- gives RiemannHypothesis from such a photon tower.
import Theorems.Thm_RH_PhotonRenorm_exists_photonTower_of_renormalized
import Theorems.Thm_RH_PhotonSector_riemannHypothesis_of_photonTower

namespace P2MW.S_RH_PhotonRenorm_riemannHypothesis_of_renormalized

theorem solution (T : RH.PhotonRenorm.RenormalizedTower) (hzf : T.LocallyZeroFree) : RiemannHypothesis :=
  (RH.PhotonRenorm.exists_photonTower_of_renormalized T hzf).elim RH.PhotonSector.riemannHypothesis_of_photonTower

end P2MW.S_RH_PhotonRenorm_riemannHypothesis_of_renormalized
