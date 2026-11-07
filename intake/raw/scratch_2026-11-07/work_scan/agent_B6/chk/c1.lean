import Mathlib
import Theorems
import Vendor
import Definitions
#check @RH.PencilGaps.evenSectorPositive_of_eichlerGram
#check @RH.ConnectLeeYang.riemannHypothesis_of_evenSector'
#check @RH.ConnectLeeYang.photonFreePositivity_of_evenSector
#check @RH.Hub.leaf_iff_mathlibRH
#check @RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree
#check @RH.riemann_hypothesis_of_zeta_ne_zero
-- Horn: rh_of_hornLimit is a re-wrap of the live PhotonFree door
example (P : Prop) (hP : P → RH.Thesis.PhotonFree.PhotonFreePositivity) (h : P) : RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs => RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree (hP h) s hs)
-- Companion
#check @RH.NaturalHodge.heckeW
