-- VENDORED from intake/raw/plans_2026-11-12/qi_level_five/CoverCore5.lean@5a0d5c1a (whole file, sealed as it is; source sha256 61fbd4519c96d1293e052b61e652299b6df14ff54e8dd59117e858ed65c5420b): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. The assembly of PFLevelK 5: checked pieces cover [0, 25], the certificate function in `MagicKW5`'s
-- form, the certificate, and PFLevelK 5 from the four region facts (checked in `Cover5.lean` from the kernel-checked
-- chunks). Level 4's `CoverCore` supplies `cover`.
import Vendor.Whole.Nov12.CheckSound5
import Vendor.Whole.Nov11.CoverCore

set_option autoImplicit false

namespace RH.QiCheck5

open RH.QiCheck RH.QiLift5 RH.QiLevelFive RH.Thesis RH.Plans.DedekindGaussian

/-- One region: checked pieces cover `[lo, lo + n h]`, so the level-5 certificate function is positive there. -/
theorem region_pos5 {lo h : ℚ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (hR : ∀ i < n, checkPiece5 (lo + (i : ℚ) * h, lo + ((i : ℚ) + 1) * h) = true)
    {τ : ℝ} (h1 : (lo : ℝ) ≤ τ) (h2 : τ ≤ (lo : ℝ) + n * h) : 0 < Fexp5 τ := by
  obtain ⟨i, hi, hl, hu⟩ := cover (h := (h : ℝ)) (by exact_mod_cast hh) hn h1 h2
  exact piece_sound5 _ _ (hR i hi) τ (by push_cast; exact hl) (by push_cast; exact hu)

/-- The level-5 certificate function equals the `lift` expression of `MagicKW5` for the rational certificate. -/
theorem Fexp5_eq (τ : ℝ) :
    Fexp5 τ = (τ ^ 2 + 1 / 4) ^ 2 * (KQ5 τ + certC * RH.Hammer.WeilCohnElkies.photonK (Real.log 5) τ)
      + ∑ j, certD j * Real.cos (τ * certS j) := by
  have hQ : τ ^ 2 + 1 / 4 ≠ 0 := by positivity
  have hsum : (cDS5.map fun ds => (ds.1 : ℝ) * Real.cos (τ * ds.2)).sum = ∑ j, certD j * Real.cos (τ * certS j) := by
    simp [cDS5, cD5, cS5, Fin.sum_univ_succ, certD, certS]
    try push_cast
    try ring_nf
  have hc : ((cCp : ℚ) : ℝ) = certCp := by unfold cCp certCp; push_cast; ring
  unfold Fexp5
  rw [hsum, hc, KQ5_eq, certC_photon]
  unfold P5
  field_simp

/-- **`PFLevelK 5` from the four checked regions.** -/
theorem pfLevelK_five_of_regions
    (hR0 : ∀ i : ℕ, i < 256 → checkPiece5 ((0 : ℚ) + (i : ℚ) * (1 / 256), (0 : ℚ) + ((i : ℚ) + 1) * (1 / 256)) = true)
    (hR1 : ∀ i : ℕ, i < 192 → checkPiece5 ((1 : ℚ) + (i : ℚ) * (1 / 64), (1 : ℚ) + ((i : ℚ) + 1) * (1 / 64)) = true)
    (hR2 : ∀ i : ℕ, i < 96 → checkPiece5 ((4 : ℚ) + (i : ℚ) * (1 / 16), (4 : ℚ) + ((i : ℚ) + 1) * (1 / 16)) = true)
    (hR3 : ∀ i : ℕ, i < 120 → checkPiece5 ((10 : ℚ) + (i : ℚ) * (1 / 8), (10 : ℚ) + ((i : ℚ) + 1) * (1 / 8)) = true) :
    PFLevelK 5 := by
  have hsmall : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 25 → 0 < Fexp5 τ := by
    intro τ h0 h25
    rcases le_or_gt τ 1 with h1 | h1
    · exact region_pos5 (lo := 0) (h := 1 / 256) (n := 256) (by norm_num) (by norm_num) hR0 (by push_cast; linarith)
        (by push_cast; linarith)
    rcases le_or_gt τ 4 with h4 | h4
    · exact region_pos5 (lo := 1) (h := 1 / 64) (n := 192) (by norm_num) (by norm_num) hR1 (by push_cast; linarith)
        (by push_cast; linarith)
    rcases le_or_gt τ 10 with h10 | h10
    · exact region_pos5 (lo := 4) (h := 1 / 16) (n := 96) (by norm_num) (by norm_num) hR2 (by push_cast; linarith)
        (by push_cast; linarith)
    · exact region_pos5 (lo := 10) (h := 1 / 8) (n := 120) (by norm_num) (by norm_num) hR3 (by push_cast; linarith)
        (by push_cast; linarith)
  let C : MagicKW5 :=
    { M := 14, d := certD, s := certS, far := certS_far, c := certC,
      lift := fun τ hτ => by
        rcases le_or_gt τ 25 with h | h
        · rw [← Fexp5_eq]; exact (hsmall τ hτ.le h).le
        · exact cert_lift_tail5 τ h.le }
  exact pfLevelK_five_of_magicW C

end RH.QiCheck5

#print axioms RH.QiCheck5.region_pos5
#print axioms RH.QiCheck5.Fexp5_eq
#print axioms RH.QiCheck5.pfLevelK_five_of_regions
