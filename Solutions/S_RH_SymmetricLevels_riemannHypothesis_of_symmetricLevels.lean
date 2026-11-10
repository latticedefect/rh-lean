-- DAG composition, not generated from a source: two frozen statements applied to each other.
-- RH.SymmetricLevels.exists_photonTower_of_symmetricLevels gives, from a symmetric level tower, a photon tower that is
-- eventually zero-free; RH.PhotonSector.riemannHypothesis_of_photonTower gives RiemannHypothesis from such a photon tower.
import Theorems.Thm_RH_SymmetricLevels_exists_photonTower_of_symmetricLevels
import Theorems.Thm_RH_PhotonSector_riemannHypothesis_of_photonTower

namespace P2MW.S_RH_SymmetricLevels_riemannHypothesis_of_symmetricLevels

theorem solution (T : RH.SymmetricLevels.SymmetricLevelTower) : RiemannHypothesis :=
  (RH.SymmetricLevels.exists_photonTower_of_symmetricLevels T).elim RH.PhotonSector.riemannHypothesis_of_photonTower

end P2MW.S_RH_SymmetricLevels_riemannHypothesis_of_symmetricLevels
