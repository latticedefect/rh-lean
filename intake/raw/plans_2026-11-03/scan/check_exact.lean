import Definitions.Def_RH_Hub
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Thesis_Transfer
import Theorems.Thm_RH_Hub_hub
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Theorems.Thm_RH_LeeYangHurwitz_riemannHypothesis_of_leeYang_stages
import Vendor.Nov01.ConnectWeil
import Theorems.Thm_RH_NaturalHodge_rh_of_natural
set_option maxHeartbeats 400000

-- exact?/apply? against the photon-free positivity leaf, with the hub, Lee-Yang, widen-core, connect-weil and natural-hodge
-- doors in scope: any unconditional closure would be found by exact?
example : RH.Thesis.PhotonFree.PhotonFreePositivity := by exact?
example : RH.ConnectWeil.WidenCore 2 := by exact?
example : RiemannHypothesis := by exact?
