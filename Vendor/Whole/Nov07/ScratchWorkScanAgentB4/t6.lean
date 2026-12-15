-- MOVED from intake/raw/scratch_2026-11-07/work_scan/agent_B4/t6.lean@3844aae6e (whole file, raw; scratch-only result).
import Vendor.Whole.Nov03.DoorWiden
import Theorems.Thm_RH_Thesis_CC_poleMoment_Q
import Theorems.Thm_RH_Thesis_CC_exists_Qpre
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
open RH.Thesis

-- poleMoment_Hop is the sealed poleMoment_Q
example {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : poleMoment (RH.Plans.DoorWiden.Hop g) = 0 :=
  RH.Thesis.CC.poleMoment_Q hg.smooth (RH.Thesis.CC.window_hasCompactSupport hg)

-- The converse of Part E, which the file leaves unfinished, follows from the sealed exists_Qpre
theorem pfLevel_iff_hop {x : ℝ} (hx : 1 < x) :
    RH.Thesis.Transfer.PFLevel x ↔ ∀ f : ℝ → ℝ, IsWindow x f → 0 ≤ weilForm x (RH.Plans.DoorWiden.Hop f) := by
  constructor
  · intro h f hf
    exact RH.Plans.DoorWiden.weilForm_Hop_nonneg_of_pfLevel h hf
  · intro H g hg hM
    obtain ⟨h, hh, he⟩ := RH.Thesis.CC.exists_Qpre hx hg hM
    have : g = RH.Plans.DoorWiden.Hop h := funext he
    rw [this]; exact H h hh
