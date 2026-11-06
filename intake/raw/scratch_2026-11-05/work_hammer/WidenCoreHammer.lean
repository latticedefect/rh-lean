import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_Transfer
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Theorems.Thm_RH_Stitch_B2_photonFree_le_two
import Theorems.Thm_RH_Thesis_Transfer_pfLevel_mono
import Theorems.Thm_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Theorems.Thm_RH_ConnectWeil_archWin_all
import Theorems.Thm_RH_ConnectWeil_weilForm_combo_all
import Theorems.Thm_RH_ConnectWeil_widenCore_iff_allSpans_all
import Theorems.Thm_RH_ConnectWeil_pfSpan_iff_index_le_one
import Theorems.Thm_RH_Thesis_CC_exists_Qpre
import Theorems.Thm_RH_Thesis_CC_cosTransform_Q
import Theorems.Thm_RH_Thesis_CC_plancherel_window
import Theorems.Thm_RH_ArchEnclosure_archKernel_mono
import Theorems.Thm_RH_Thesis_CC_archKernel_ge_partial
import Theorems.Thm_RH_Thesis_BanachWiden_widen_core_of_banach_approx

open RH.Thesis

/-- The hole, verbatim. -/
theorem hole (n : ℕ) (hn : 2 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g := by
  intro g hg hM
  sorry

/-- Its first rung, n = 2. -/
theorem hole_two (h : RH.Thesis.Transfer.PFLevel 2) :
    ∀ g : ℝ → ℝ, IsWindow 3 g → poleMoment g = 0 → 0 ≤ weilForm 2 g := by
  intro g hg hM
  sorry
