-- MOVED from intake/raw/plans_2026-11-12/odd_prime_two/check/OddCoverCore.lean@b75b7a677 (whole file, raw).
-- rh-lean's own. The assembly of the odd-sector certificate: the checked pieces cover (0, 76] (`cover` and
-- `region_pos`, level 4's `CoverCore` adapted), the tail `τ ≥ 76` from the sealed `archKernel_ge_log_sharp`, and the
-- nonnegativity on `τ > 0` from the three region facts (checked in `OddCover.lean` from the kernel-checked chunks).
import Vendor.Whole.Nov12.OddPrimeTwo.OddCheckSound
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_archKernel_ge_log_sharp

set_option autoImplicit false

namespace RH.OddPrimeTwo.Check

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

/-- One region: checked pieces cover `[lo, lo + n h]`, so the certificate function is positive there. -/
theorem region_pos {lo h : ℚ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (hR : ∀ i < n, checkPiece (lo + (i : ℚ) * h, lo + ((i : ℚ) + 1) * h) = true)
    {τ : ℝ} (h1 : (lo : ℝ) ≤ τ) (h2 : τ ≤ (lo : ℝ) + n * h) : 0 < oddCertG τ := by
  obtain ⟨i, hi, hl, hu⟩ := cover (h := (h : ℝ)) (by exact_mod_cast hh) hn h1 h2
  exact piece_sound _ _ (hR i hi) τ (by push_cast; exact hl) (by push_cast; exact hu)

theorem certD_sum_abs : ∑ j : Fin 29, |(certD j : ℝ)| ≤ 2250 := by
  have h : ∑ j : Fin 29, |certD j| ≤ (2250 : ℚ) := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at this
  exact this

theorem certE_sum_abs : ∑ j : Fin 29, |(certE j : ℝ)| ≤ 637 / 1000 := by
  have h : ∑ j : Fin 29, |certE j| ≤ (637 / 1000 : ℚ) := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at this
  exact this

/-- **The tail `τ ≥ 76`.** There `k(τ) ≥ log 12 − 17/76 ≥ 2.16` (sealed `archKernel_ge_log_sharp`), so
`G(τ) ≥ τ² (2.16 − 0.981 − λ − Σ|e_j|) − Σ|d_j| ≥ 0.53 τ² − 2250 > 0`. -/
theorem oddCert_tail (τ : ℝ) (hτ : 76 ≤ τ) : 0 ≤ oddCertG τ := by
  have hk := RH.Plans.DigammaFix.ArchLogSharp.archKernel_ge_log_sharp (show (3 : ℝ) ≤ τ by linarith)
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h12 : (12 : ℝ) ≤ τ / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlog12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  have hlog : Real.log 12 ≤ Real.log (τ / (2 * Real.pi)) := Real.log_le_log (by norm_num) h12
  have h17 : 17 / τ ≤ 17 / 76 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hsq : Real.sqrt 2 < 1.41422 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq0 := Real.sqrt_nonneg 2
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprime : Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) ≤ 0.981 := by
    have hc := Real.cos_le_one (τ * Real.log 2)
    have hsl : 0 ≤ Real.sqrt 2 * Real.log 2 := by positivity
    have h1 : Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) ≤ Real.sqrt 2 * Real.log 2 := by nlinarith
    have h2 : Real.sqrt 2 * Real.log 2 ≤ 1.41422 * 0.6931471808 := by
      norm_num at hl2'
      nlinarith
    norm_num at h2 ⊢
    linarith
  have hlam : ((lam : ℚ) : ℝ) = 7 / 1000 := by unfold lam; push_cast; ring
  have hK : 1.17 ≤ RH.Thesis.archKernel τ - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) - (lam : ℝ) := by
    rw [hlam]
    norm_num at hl2 ⊢
    linarith
  -- the cosine sum
  have hterm : ∀ j : Fin 29, -(|(certD j : ℝ)| + |(certE j : ℝ)| * τ ^ 2)
      ≤ ((certD j : ℝ) + (certE j : ℝ) * τ ^ 2) * Real.cos (τ * (certS j : ℝ)) := by
    intro j
    have hc := Real.abs_cos_le_one (τ * (certS j : ℝ))
    have hw : |(certD j : ℝ) + (certE j : ℝ) * τ ^ 2| ≤ |(certD j : ℝ)| + |(certE j : ℝ)| * τ ^ 2 := by
      calc |(certD j : ℝ) + (certE j : ℝ) * τ ^ 2| ≤ |(certD j : ℝ)| + |(certE j : ℝ) * τ ^ 2| := abs_add_le _ _
        _ = |(certD j : ℝ)| + |(certE j : ℝ)| * τ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg τ)]
    have : |((certD j : ℝ) + (certE j : ℝ) * τ ^ 2) * Real.cos (τ * (certS j : ℝ))|
        ≤ |(certD j : ℝ)| + |(certE j : ℝ)| * τ ^ 2 := by
      rw [abs_mul]
      calc |(certD j : ℝ) + (certE j : ℝ) * τ ^ 2| * |Real.cos (τ * (certS j : ℝ))|
          ≤ (|(certD j : ℝ)| + |(certE j : ℝ)| * τ ^ 2) * 1 :=
            mul_le_mul hw hc (abs_nonneg _) (le_trans (abs_nonneg _) hw)
        _ = _ := mul_one _
    linarith [neg_abs_le (((certD j : ℝ) + (certE j : ℝ) * τ ^ 2) * Real.cos (τ * (certS j : ℝ)))]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hD := certD_sum_abs
  have hE := certE_sum_abs
  have hτ2 : 5776 ≤ τ ^ 2 := by nlinarith
  have hE' : (∑ j : Fin 29, |(certE j : ℝ)|) * τ ^ 2 ≤ 637 / 1000 * τ ^ 2 :=
    mul_le_mul_of_nonneg_right hE (sq_nonneg τ)
  have hKτ : 1.17 * τ ^ 2 ≤ τ ^ 2 * (RH.Thesis.archKernel τ - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2)
      - (lam : ℝ)) := by nlinarith
  unfold oddCertG
  norm_num at hKτ ⊢
  linarith

/-- **The odd-sector certificate is nonnegative, from the three checked regions** of `(0, 76]` and the tail. -/
theorem oddCert_nonneg_of_regions
    (hR0 : ∀ i : ℕ, i < 128 → checkPiece ((0 : ℚ) + (i : ℚ) * (1 / 32 : ℚ), (0 : ℚ) + ((i : ℚ) + 1) * (1 / 32 : ℚ)) = true)
    (hR1 : ∀ i : ℕ, i < 104 → checkPiece ((4 : ℚ) + (i : ℚ) * (1 / 4 : ℚ), (4 : ℚ) + ((i : ℚ) + 1) * (1 / 4 : ℚ)) = true)
    (hR2 : ∀ i : ℕ, i < 92 → checkPiece ((30 : ℚ) + (i : ℚ) * (1 / 2 : ℚ), (30 : ℚ) + ((i : ℚ) + 1) * (1 / 2 : ℚ)) = true) :
    ∀ τ : ℝ, 0 < τ → 0 ≤ oddCertG τ := by
  intro τ hτ
  rcases le_or_gt τ 76 with h76 | h76
  · rcases le_or_gt τ 4 with h4 | h4
    · exact (region_pos (lo := 0) (h := 1 / 32) (n := 128) (by norm_num) (by norm_num) hR0
        (by push_cast; linarith) (by push_cast; linarith)).le
    rcases le_or_gt τ 30 with h30 | h30
    · exact (region_pos (lo := 4) (h := 1 / 4) (n := 104) (by norm_num) (by norm_num) hR1
        (by push_cast; linarith) (by push_cast; linarith)).le
    · exact (region_pos (lo := 30) (h := 1 / 2) (n := 92) (by norm_num) (by norm_num) hR2
        (by push_cast; linarith) (by push_cast; linarith)).le
  · exact oddCert_tail τ h76.le

/-- Every certificate frequency lies beyond `log(11/5)` (`log(11/5) < 0.8885 ≤ s_j`, from `11/5 < 1 + x + x²/2 ≤ eˣ` at
`x = 0.888457`): the far cosines are invisible to the odd form at level `11/5`. -/
theorem certS_far : ∀ j : Fin 29, Real.log (11 / 5) < (certS j : ℝ) := by
  have hx : Real.log (11 / 5) < (888457 / 1000000 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 888457 / 1000000 by norm_num)
    norm_num at this ⊢
    linarith
  have hS' : ∀ j : Fin 29, (888457 / 1000000 : ℚ) ≤ certS j := by decide +kernel
  intro j
  have hS := hS' j
  have : ((888457 / 1000000 : ℚ) : ℝ) ≤ (certS j : ℝ) := by exact_mod_cast hS
  push_cast at this
  linarith

end RH.OddPrimeTwo.Check

#print axioms RH.OddPrimeTwo.Check.cover
#print axioms RH.OddPrimeTwo.Check.region_pos
#print axioms RH.OddPrimeTwo.Check.oddCert_tail
#print axioms RH.OddPrimeTwo.Check.oddCert_nonneg_of_regions
#print axioms RH.OddPrimeTwo.Check.certS_far
