import Definitions.Def_RH_Thesis_Transfer
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq
import Theorems.Thm_RH_Thesis_Transfer_pfLevel_mono
import Theorems.Thm_RH_Stitch_B2_photonFree_le_two

open RH.Thesis

/-- The hole, verbatim (intake/raw/plans_2026-11-01/stitch/Stitch.lean:1130). -/
abbrev WidenCore : Prop := ∀ (n : ℕ), 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
    ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g

theorem a01 : WidenCore := by intro n hn h g hg hM; exact h g hg hM
theorem a02 : WidenCore := by
  intro n hn h g hg hM; rw [← RH.Stitch.TransferStep.weilForm_succ_eq hn hg]; exact h g hg hM
theorem a03 : WidenCore := by intro n hn h g hg hM; unfold weilForm; positivity
theorem a04 : WidenCore := by
  intro n hn h g hg hM; exact RH.Stitch.B2.photonFree_le_two n (by linarith) (by norm_cast; omega) g hg hM
theorem a05 : WidenCore := by
  intro n hn h g hg hM; exact RH.Thesis.Transfer.pfLevel_mono (by norm_cast; omega) (by linarith) h g hg hM
theorem a06 : WidenCore := by intro n hn h g hg hM; aesop
theorem a07 : WidenCore := by intro n hn h g hg hM; simp_all [weilForm, poleMoment]
theorem a08 : WidenCore := by intro n hn h g hg hM; unfold weilForm; nlinarith [sq_nonneg (poleMoment g)]
theorem a09 : WidenCore := by
  intro n hn h g hg hM; exact h g { hg with support := fun w hw => hg.support w (by linarith) } hM
theorem a10 : WidenCore := by intro n hn h g hg hM; tauto
theorem a11 : WidenCore := by
  intro n hn h g hg hM
  have h2 := RH.Stitch.TransferStep.weilForm_succ_eq hn hg
  linarith [h g]
theorem a12 : WidenCore := by
  intro n hn h g hg hM; unfold RH.Thesis.Transfer.PFLevel at h; specialize h g; tauto
theorem a13 : WidenCore := by
  intro n hn h g hg hM; by_contra hneg; push_neg at hneg; exact absurd hneg (by positivity)
theorem a14 : WidenCore := by intro n hn h g hg hM; exact?
theorem a15 : WidenCore := by
  intro n hn h g hg hM
  induction n with
  | zero => omega
  | succ k ih => exact h g hg hM

/-- The insight as Lean can state it: if the Weil form at level n is a Gram form (a "Gaussian packet":
`W(g) = ‖V g‖²` for some map into a real inner product space), positivity is immediate. -/
theorem a16 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → (ℝ → ℝ) → H) (hV : ∀ (n : ℕ) g, weilForm (n : ℝ) g = ‖V n g‖ ^ 2) : WidenCore := by
  intro n hn h g hg hM; rw [hV n g]; positivity
