import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Definitions.Def_RH_ConnectWeil
open RH.Thesis
example (hRH : _root_.RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n) : RH.ConnectWeil.WidenCore n := by
  have hPF : RH.Thesis.PhotonFree.PhotonFreePositivity :=
    RH.Hub.leaf_iff_photonFree.mp (RH.Hub.leaf_iff_mathlibRH.mpr hRH)
  refine (RH.Stitch.TransferStep.widen_core_iff hn).mpr fun g hg hM => hPF _ ?_ g hg hM
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith
example {n : ℕ} (hn : 2 ≤ n) : RH.ConnectWeil.WidenCore n ↔ RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) :=
  RH.Stitch.TransferStep.widen_core_iff hn
