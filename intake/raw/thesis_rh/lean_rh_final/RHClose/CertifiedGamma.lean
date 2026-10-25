import RHClose.CertifiedLog
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Brick 4a: Euler's constant between two corrected harmonic sequences

`sUp n = Hₙ − log n − 1/(2n) + 1/(12n²)` decreases and `tLow n = sUp n − 1/(120n⁴)` increases (for `n ≥ 1`); both tend
to `γ` (`Real.tendsto_harmonic_sub_log`). Hence `tLow n ≤ γ ≤ sUp n` for every `n ≥ 1`, a window of width `1/(120n⁴)`.

Each step reduces, through the artanh bounds of `CertifiedLog` for `log((n+1)/n)` (`x = 1/(2n+1)`), to a rational
function of `k = n − 1` whose numerator and denominator have positive coefficients (generated with sympy, checked
by `field_simp; ring`, closed by `positivity`). Shown search: corrected Euler–Mascheroni bounds — Mathlib has only
`Hₙ − log(n+1) < γ < Hₙ − log n`; none in the five trees.
-/

namespace RHClose.CertifiedGamma

open Real Filter Topology RHClose.CertifiedLog

noncomputable def sUp (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - 1 / (2 * (n : ℝ)) + 1 / (12 * (n : ℝ) ^ 2)

noncomputable def tLow (n : ℕ) : ℝ := sUp n - 1 / (120 * (n : ℝ) ^ 4)

theorem artanh_x (k : ℕ) :
    (((k : ℝ) + 2) / ((k : ℝ) + 1) - 1) / (((k : ℝ) + 2) / ((k : ℝ) + 1) + 1) =
      1 / (2 * ((k : ℝ) + 1) + 1) := by
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

theorem r_ge_one (k : ℕ) : (1 : ℝ) ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
  rw [le_div_iff₀ (by positivity)]; linarith

theorem log_ratio (k : ℕ) :
    Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) = Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
  rw [Real.log_div (by positivity) (by positivity)]

theorem harmonic_step (k : ℕ) :
    (harmonic (k + 2) : ℝ) = (harmonic (k + 1) : ℝ) + 1 / ((k : ℝ) + 2) := by
  rw [harmonic_succ]; push_cast; ring

theorem sUp_step (k : ℕ) : sUp (k + 2) ≤ sUp (k + 1) := by
  set y : ℝ := 1 / (2 * ((k : ℝ) + 1) + 1) with hy
  have hL := log_ge_artanh (r_ge_one k) 3
  rw [artanh_x, ← hy] at hL
  have hsum : artanhSum y 3 = 2 * (y + y ^ 3 / 3 + y ^ 5 / 5) := by
    simp only [artanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  rw [hsum] at hL
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3 : 2 * ((k : ℝ) + 1) + 1 ≠ 0 := by positivity
  have key : 0 ≤ -(1 / ((k : ℝ) + 2)) - 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 2)) +
      1 / (12 * ((k : ℝ) + 1) ^ 2) - 1 / (12 * ((k : ℝ) + 2) ^ 2) +
      2 * (y + y ^ 3 / 3 + y ^ 5 / 5) := by
    have : -(1 / ((k : ℝ) + 2)) - 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 2)) +
        1 / (12 * ((k : ℝ) + 1) ^ 2) - 1 / (12 * ((k : ℝ) + 2) ^ 2) +
        2 * (y + y ^ 3 / 3 + y ^ 5 / 5) =
        ((64 : ℝ) * (k : ℝ) ^ 4 + (384 : ℝ) * (k : ℝ) ^ 3 + (862 : ℝ) * (k : ℝ) ^ 2 + (858 : ℝ) * (k : ℝ) + (321 : ℝ)) / ((1920 : ℝ) * (k : ℝ) ^ 9 + (25920 : ℝ) * (k : ℝ) ^ 8 + (154560 : ℝ) * (k : ℝ) ^ 7 + (534240 : ℝ) * (k : ℝ) ^ 6 + (1179480 : ℝ) * (k : ℝ) ^ 5 + (1724580 : ℝ) * (k : ℝ) ^ 4 + (1669680 : ℝ) * (k : ℝ) ^ 3 + (1031940 : ℝ) * (k : ℝ) ^ 2 + (369360 : ℝ) * (k : ℝ) + (58320 : ℝ)) := by
      rw [hy]; field_simp; ring
    rw [this]; positivity
  unfold sUp
  rw [harmonic_step]
  push_cast
  have hlr := log_ratio k
  linarith [hL, key, hlr]

theorem tLow_step (k : ℕ) : tLow (k + 1) ≤ tLow (k + 2) := by
  set y : ℝ := 1 / (2 * ((k : ℝ) + 1) + 1) with hy
  have hL := log_le_artanh (r_ge_one k) 4
  rw [artanh_x, ← hy] at hL
  have hsum : artanhSum y 4 = 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7) := by
    simp only [artanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  have htl : (2 : ℝ) / (2 * ((4 : ℕ) : ℝ) + 1) * y ^ (2 * 4 + 1) / (1 - y ^ 2) =
      2 / 9 * y ^ 9 / (1 - y ^ 2) := by norm_num
  rw [hsum, htl] at hL
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3 : 2 * ((k : ℝ) + 1) + 1 ≠ 0 := by positivity
  have hyp : 0 < y := by rw [hy]; positivity
  have hyl : y < 1 := by
    rw [hy, div_lt_one (by positivity)]; have := (k.cast_nonneg : (0 : ℝ) ≤ k); linarith
  have hy2 : 1 - y ^ 2 ≠ 0 := (by nlinarith : (0 : ℝ) < 1 - y ^ 2).ne'
  have hB : (2 * ((k : ℝ) + 1) + 1) ^ 2 - 1 ≠ 0 := by
    have : (0 : ℝ) < (2 * ((k : ℝ) + 1) + 1) ^ 2 - 1 := by
      have := (k.cast_nonneg : (0 : ℝ) ≤ k); nlinarith
    exact this.ne'
  have key : 0 ≤ 1 / ((k : ℝ) + 2) + 1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2)) -
      1 / (12 * ((k : ℝ) + 1) ^ 2) + 1 / (12 * ((k : ℝ) + 2) ^ 2) -
      (2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7) + 2 / 9 * y ^ 9 / (1 - y ^ 2)) +
      1 / (120 * ((k : ℝ) + 1) ^ 4) - 1 / (120 * ((k : ℝ) + 2) ^ 4) := by
    have : 1 / ((k : ℝ) + 2) + 1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2)) -
        1 / (12 * ((k : ℝ) + 1) ^ 2) + 1 / (12 * ((k : ℝ) + 2) ^ 2) -
        (2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7) + 2 / 9 * y ^ 9 / (1 - y ^ 2)) +
        1 / (120 * ((k : ℝ) + 1) ^ 4) - 1 / (120 * ((k : ℝ) + 2) ^ 4) =
        ((7680 : ℝ) * (k : ℝ) ^ 8 + (92160 : ℝ) * (k : ℝ) ^ 7 + (483328 : ℝ) * (k : ℝ) ^ 6 + (1446912 : ℝ) * (k : ℝ) ^ 5 + (2704302 : ℝ) * (k : ℝ) ^ 4 + (3231252 : ℝ) * (k : ℝ) ^ 3 + (2410320 : ℝ) * (k : ℝ) ^ 2 + (1026198 : ℝ) * (k : ℝ) + (190913 : ℝ)) / ((322560 : ℝ) * (k : ℝ) ^ 15 + (7257600 : ℝ) * (k : ℝ) ^ 14 + (75882240 : ℝ) * (k : ℝ) ^ 13 + (489041280 : ℝ) * (k : ℝ) ^ 12 + (2172502080 : ℝ) * (k : ℝ) ^ 11 + (7046313120 : ℝ) * (k : ℝ) ^ 10 + (17236553040 : ℝ) * (k : ℝ) ^ 9 + (32379487560 : ℝ) * (k : ℝ) ^ 8 + (47092832640 : ℝ) * (k : ℝ) ^ 7 + (53024826960 : ℝ) * (k : ℝ) ^ 6 + (45841405680 : ℝ) * (k : ℝ) ^ 5 + (29881058760 : ℝ) * (k : ℝ) ^ 4 + (14214916800 : ℝ) * (k : ℝ) ^ 3 + (4658834880 : ℝ) * (k : ℝ) ^ 2 + (940584960 : ℝ) * (k : ℝ) + (88179840 : ℝ)) := by
      rw [hy]; field_simp; ring
    rw [this]; positivity
  unfold tLow sUp
  rw [harmonic_step]
  push_cast
  have hlr := log_ratio k
  linarith [hL, key, hlr]

theorem tendsto_sUp : Tendsto sUp atTop (𝓝 eulerMascheroniConstant) := by
  have h1 := tendsto_harmonic_sub_log
  have h2 : Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ))) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).congr fun n => by ring
  have h3 : Tendsto (fun n : ℕ => 1 / (12 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat.pow 2).const_mul (1 / 12 : ℝ)
    rw [zero_pow two_ne_zero, mul_zero] at this
    exact this.congr fun n => by ring
  have := (h1.sub h2).add h3
  rw [sub_zero, add_zero] at this
  exact this.congr fun n => by simp [sUp]

theorem tendsto_tLow : Tendsto tLow atTop (𝓝 eulerMascheroniConstant) := by
  have h4 : Tendsto (fun n : ℕ => 1 / (120 * (n : ℝ) ^ 4)) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat.pow 4).const_mul (1 / 120 : ℝ)
    rw [zero_pow four_ne_zero, mul_zero] at this
    exact this.congr fun n => by ring
  have := tendsto_sUp.sub h4
  rw [sub_zero] at this
  exact this.congr fun n => by simp [tLow]

/-- **Euler's constant, sandwiched.** For every `n ≥ 1`. -/
theorem tLow_le_gamma_le_sUp (k : ℕ) :
    tLow (k + 1) ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ sUp (k + 1) := by
  have hanti : Antitone fun j => sUp (j + 1) := antitone_nat_of_succ_le fun j => sUp_step j
  have hmono : Monotone fun j => tLow (j + 1) := monotone_nat_of_le_succ fun j => tLow_step j
  have hs : Tendsto (fun j => sUp (j + 1)) atTop (𝓝 eulerMascheroniConstant) :=
    tendsto_sUp.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun j => tLow (j + 1)) atTop (𝓝 eulerMascheroniConstant) :=
    tendsto_tLow.comp (tendsto_add_atTop_nat 1)
  exact ⟨hmono.ge_of_tendsto ht k, hanti.le_of_tendsto hs k⟩

end RHClose.CertifiedGamma

#print axioms RHClose.CertifiedGamma.sUp_step
#print axioms RHClose.CertifiedGamma.tLow_step
#print axioms RHClose.CertifiedGamma.tLow_le_gamma_le_sUp
