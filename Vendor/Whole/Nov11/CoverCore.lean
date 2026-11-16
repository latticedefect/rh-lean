-- VENDORED from intake/raw/plans_2026-11-11/qi_level_four/CoverCore.lean@7f490645 (whole file, sealed as it is; source sha256 b75f12f097a9b1beba76bb4fb76f5b6b9be699260ff1c68afa39bad4387eee81): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. The assembly of PFLevelK 4: the cover of [0, 20] by the checked pieces, the certificate function in the
-- certificate's form, the certificate, and PFLevelK 4 from the four region facts (checked in `Cover.lean` from the
-- kernel-checked chunks).
import Vendor.Whole.Nov11.CheckSound
import Definitions.Def_U63_Lift
import Vendor.Nov11.Lift
import Theorems.Thm_RH_QiLift_photonK_closed
import Theorems.Thm_RH_QiLift_photonK_four
import Theorems.Thm_RH_QiLift_KQ_eq
import Theorems.Thm_RH_QiLift_log_two_bounds
import Theorems.Thm_RH_QiLift_log_four_eq
import Theorems.Thm_RH_QiLift_sqrt_two_lt
import Theorems.Thm_RH_QiLift_certS_far
import Theorems.Thm_RH_QiLift_certD_sum_abs
import Theorems.Thm_RH_QiLift_certC_abs
import Theorems.Thm_RH_QiLift_lift_tail
import Theorems.Thm_RH_QiLift_cert_lift_tail
import Definitions.Def_U63_LevelFour
import Vendor.Nov11.LevelFour
import Theorems.Thm_RH_QiLevelFour_chi4_four
import Theorems.Thm_RH_QiLevelFour_primeCombK_four
import Theorems.Thm_RH_QiLevelFour_primeCombK_three
import Theorems.Thm_RH_QiLevelFour_weilFormK_eq_QK
import Theorems.Thm_RH_QiLevelFour_weilFormK_four
import Theorems.Thm_RH_QiLevelFour_weilFormK_three_eq
import Theorems.Thm_RH_QiLevelFour_pfLevelK_four_iff
import Theorems.Thm_RH_QiLevelFour_QK_eq_spectral
import Theorems.Thm_RH_QiLevelFour_integrableOn_sq_KQ
import Theorems.Thm_RH_QiLevelFour_pfLevelK_four_of_magic
import Theorems.Thm_RH_QiLevelFour_pfLevelK_four_of_magicW
import Definitions.Def_U63_DedekindGaussian
import Vendor.Nov08.DedekindGaussian
import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_cases
import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_two
import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_three
import Theorems.Thm_RH_Plans_DedekindGaussian_weightK_nonneg
import Theorems.Thm_RH_Plans_DedekindGaussian_primeComb_add_primeCombChi
import Theorems.Thm_RH_Plans_DedekindGaussian_primeCombChi_three
import Theorems.Thm_RH_Plans_DedekindGaussian_weilFormK_three
import Theorems.Thm_RH_Plans_DedekindGaussian_digamma_sub_digamma_one_sub
import Theorems.Thm_RH_Plans_DedekindGaussian_re_cot_quarter
import Theorems.Thm_RH_Plans_DedekindGaussian_re_digamma_three_quarters_sub_one_quarter
import Theorems.Thm_RH_Plans_DedekindGaussian_archKernelChi_sub_archKernel
import Theorems.Thm_RH_Plans_DedekindGaussian_riemannHypothesis_of_dedekindGaussian_ne_zero
import Theorems.Thm_RH_Plans_DedekindGaussian_LFunction_chiC_one_ne_zero

set_option autoImplicit false

namespace RH.QiCheck

open RH.QiLift RH.QiLevelFour RH.Thesis RH.Plans.DedekindGaussian

/-- Every point of `[lo, lo + n h]` lies in one of the `n` pieces `[lo + i h, lo + (i + 1) h]`. -/
theorem cover {lo h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) {τ : ℝ} (h1 : lo ≤ τ) (h2 : τ ≤ lo + n * h) :
    ∃ i < n, lo + i * h ≤ τ ∧ τ ≤ lo + (i + 1) * h := by
  set m := ⌊(τ - lo) / h⌋₊ with hm
  have hq0 : 0 ≤ (τ - lo) / h := div_nonneg (by linarith) hh.le
  have hfl := Nat.floor_le hq0
  have hlt := Nat.lt_floor_add_one ((τ - lo) / h)
  by_cases hmn : m < n
  · refine ⟨m, hmn, ?_, ?_⟩
    · have : (m : ℝ) * h ≤ τ - lo := by rw [← le_div_iff₀ hh]; exact hfl
      linarith
    · have : τ - lo < ((m : ℝ) + 1) * h := by rw [← div_lt_iff₀ hh]; exact hlt
      linarith
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · have hmn' : (n : ℝ) ≤ m := by exact_mod_cast not_lt.mp hmn
      have : (n : ℝ) * h ≤ τ - lo := by rw [← le_div_iff₀ hh]; linarith
      have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hc]; nlinarith
    · have hc : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
      rw [hc]; exact h2

/-- One region: checked pieces cover `[lo, lo + n h]`, so `F > 0` there. -/
theorem region_pos {lo h : ℚ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (hR : ∀ i < n, checkPiece (lo + (i : ℚ) * h, lo + ((i : ℚ) + 1) * h) = true)
    {τ : ℝ} (h1 : (lo : ℝ) ≤ τ) (h2 : τ ≤ (lo : ℝ) + n * h) : 0 < Fexp τ := by
  obtain ⟨i, hi, hl, hu⟩ := cover (h := (h : ℝ)) (by exact_mod_cast hh) hn h1 h2
  exact piece_sound _ _ (hR i hi) τ (by push_cast; exact hl) (by push_cast; exact hu)

/-- The certificate function equals the `lift` expression of `MagicKW` for the rational certificate. -/
theorem Fexp_eq (τ : ℝ) :
    Fexp τ = (τ ^ 2 + 1 / 4) ^ 2 * (KQ τ + certC * RH.Hammer.WeilCohnElkies.photonK (Real.log 4) τ)
      + ∑ j, certD j * Real.cos (τ * certS j) := by
  have hQ : τ ^ 2 + 1 / 4 ≠ 0 := by positivity
  have hsum : (cDS.map fun ds => (ds.1 : ℝ) * Real.cos (τ * ds.2)).sum = ∑ j, certD j * Real.cos (τ * certS j) := by
    simp [cDS, cD, cS, Fin.sum_univ_seven, certD, certS]
    try push_cast
    try ring_nf
  have hc : ((cC : ℚ) : ℝ) = certC := by unfold cC certC; push_cast; ring
  unfold Fexp
  rw [hsum, hc, KQ_eq, photonK_four]
  field_simp

/-- **`PFLevelK 4` from the four checked regions.** -/
theorem pfLevelK_four_of_regions
    (hR0 : ∀ i : ℕ, i < 128 → checkPiece ((0 : ℚ) + (i : ℚ) * (1 / 128), (0 : ℚ) + ((i : ℚ) + 1) * (1 / 128)) = true)
    (hR1 : ∀ i : ℕ, i < 192 → checkPiece ((1 : ℚ) + (i : ℚ) * (1 / 64), (1 : ℚ) + ((i : ℚ) + 1) * (1 / 64)) = true)
    (hR2 : ∀ i : ℕ, i < 96 → checkPiece ((4 : ℚ) + (i : ℚ) * (1 / 16), (4 : ℚ) + ((i : ℚ) + 1) * (1 / 16)) = true)
    (hR3 : ∀ i : ℕ, i < 80 → checkPiece ((10 : ℚ) + (i : ℚ) * (1 / 8), (10 : ℚ) + ((i : ℚ) + 1) * (1 / 8)) = true) :
    PFLevelK 4 := by
  have hsmall : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 20 → 0 < Fexp τ := by
    intro τ h0 h20
    rcases le_or_gt τ 1 with h1 | h1
    · exact region_pos (lo := 0) (h := 1 / 128) (n := 128) (by norm_num) (by norm_num) hR0 (by push_cast; linarith)
        (by push_cast; linarith)
    rcases le_or_gt τ 4 with h4 | h4
    · exact region_pos (lo := 1) (h := 1 / 64) (n := 192) (by norm_num) (by norm_num) hR1 (by push_cast; linarith)
        (by push_cast; linarith)
    rcases le_or_gt τ 10 with h10 | h10
    · exact region_pos (lo := 4) (h := 1 / 16) (n := 96) (by norm_num) (by norm_num) hR2 (by push_cast; linarith)
        (by push_cast; linarith)
    · exact region_pos (lo := 10) (h := 1 / 8) (n := 80) (by norm_num) (by norm_num) hR3 (by push_cast; linarith)
        (by push_cast; linarith)
  let C : MagicKW :=
    { M := 7, d := certD, s := certS, far := certS_far, c := certC,
      lift := fun τ hτ => by
        rcases le_or_gt τ 20 with h | h
        · rw [← Fexp_eq]; exact (hsmall τ hτ.le h).le
        · exact cert_lift_tail τ h.le }
  exact pfLevelK_four_of_magicW C

end RH.QiCheck

#print axioms RH.QiCheck.cover
#print axioms RH.QiCheck.region_pos
#print axioms RH.QiCheck.Fexp_eq
#print axioms RH.QiCheck.pfLevelK_four_of_regions
