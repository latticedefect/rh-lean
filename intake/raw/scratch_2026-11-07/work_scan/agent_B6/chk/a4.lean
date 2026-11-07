import Mathlib
import Theorems
import Vendor
import Definitions
open RH.Thesis
example (C : RH.HodgeRealisation.SpecZCohomology) : PhotonFree.PhotonFreePositivity :=
  RH.Hub.leaf_iff_photonFree.1 (RH.Hub.leaf_iff_mathlibRH.2 (RH.HodgeRealisation.rh_of_hodgeRealisation_vendored (RH.HodgeRealisation.hodgeRealisation_of_specZCohomology C)))
#check @RH.ConnectLeeYang.photonFreePositivity_of_evenSector
