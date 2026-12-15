-- MOVED from intake/raw/plans_2026-11-12/odd_prime_two/check/OddK0.lean@b75b7a677 (whole file, raw).
-- rh-lean's own. A sharp lower bound of the archimedean kernel at 0, `K0L ≤ k(0)` (`K0L = −5.3721934738`, true value
-- `−5.37218342`): the sealed closed form `k(0) = −γ − π/2 − 3 log 2 − log π`, Euler's constant from above by the
-- decreasing sequence `H_n − log(n + ½)` at `n = 64`, and `log(4/π)` from below by five terms of the series of
-- `log((1 + y)/(1 − y))`.
import Mathlib
import Theorems.Thm_RH_Plans_DigammaFix_DigammaQuarter_archKernel_zero_closed
import Vendor.Whole.Nov12.OddPrimeTwo.OddCheckComp

set_option autoImplicit false

namespace RH.OddPrimeTwo.Check

open Filter Topology

/-- `2x/(2 + x) ≤ log(1 + x)` for `x ≥ 0`: the first term of the series of `log((1 + y)/(1 − y))`, `y = x/(2 + x)`.
It bounds Euler's constant from above and `log(4/π)`, `log(129/128)` from below in the lower bound of `k(0)`. -/
theorem log_one_add_ge {x : ℝ} (hx : 0 ≤ x) : 2 * x / (2 + x) ≤ Real.log (1 + x) := by
  set y := x / (2 + x) with hy
  have h2x : 0 < 2 + x := by linarith
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one h2x]; linarith
  have habs : |y| < 1 := by rw [abs_of_nonneg hy0]; exact hy1
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have h1 : 1 + y = (2 + 2 * x) / (2 + x) := by rw [hy]; field_simp; ring
  have h2 : 1 - y = 2 / (2 + x) := by rw [hy]; field_simp; ring
  have hlog : Real.log (1 + y) - Real.log (1 - y) = Real.log (1 + x) := by
    rw [← Real.log_div (by rw [h1]; positivity) (by rw [h2]; positivity), h1, h2]
    congr 1
    field_simp
  have hle := le_hasSum hs 0 (fun j _ => by positivity)
  rw [hlog] at hle
  calc 2 * x / (2 + x) = 2 * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * y ^ (2 * 0 + 1) := by rw [hy]; push_cast; ring
    _ ≤ Real.log (1 + x) := hle

/-- `H_{n+1} − log(n + 3/2) ≤ H_n − log(n + ½)`: the sequence `H_n − log(n + ½)` decreases (to Euler's constant), so each
term bounds Euler's constant from above. -/
theorem dseq_succ_le (n : ℕ) :
    ((harmonic (n + 1) : ℚ) : ℝ) - Real.log (((n + 1 : ℕ) : ℝ) + 1 / 2)
      ≤ ((harmonic n : ℚ) : ℝ) - Real.log ((n : ℝ) + 1 / 2) := by
  have hH : ((harmonic (n + 1) : ℚ) : ℝ) = (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) := by
    rw [harmonic_succ]; push_cast; ring
  have hx0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1 / 2) := by positivity
  have h := log_one_add_ge hx0
  have hn : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have e1 : 1 + 1 / ((n : ℝ) + 1 / 2) = ((n : ℝ) + 3 / 2) / ((n : ℝ) + 1 / 2) := by field_simp; ring
  have e2 : 2 * (1 / ((n : ℝ) + 1 / 2)) / (2 + 1 / ((n : ℝ) + 1 / 2)) = 1 / ((n : ℝ) + 1) := by
    field_simp; ring
  rw [e1, Real.log_div (by positivity) (by positivity), e2] at h
  rw [hH]
  have e3 : (((n + 1 : ℕ) : ℝ) + 1 / 2) = (n : ℝ) + 3 / 2 := by push_cast; ring
  rw [e3]
  linarith

/-- `H_n − log(n + ½) → γ`. -/
theorem tendsto_dseq :
    Tendsto (fun n : ℕ => ((harmonic n : ℚ) : ℝ) - Real.log ((n : ℝ) + 1 / 2)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1 / 2) - Real.log (n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_log_comp_add_sub_log (1 / 2)).comp tendsto_natCast_atTop_atTop
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' (Eventually.of_forall fun n => ?_)
  ring

/-- **Euler's constant from above**: `γ ≤ H_64 − log(64 + ½)`. -/
theorem euler_le_dseq64 :
    Real.eulerMascheroniConstant ≤ ((harmonic 64 : ℚ) : ℝ) - Real.log ((64 : ℝ) + 1 / 2) := by
  have hanti : Antitone (fun n : ℕ => ((harmonic n : ℚ) : ℝ) - Real.log ((n : ℝ) + 1 / 2)) :=
    antitone_nat_of_succ_le dseq_succ_le
  have := hanti.le_of_tendsto tendsto_dseq 64
  simpa using this

theorem harmonic_64 : harmonic 64 = 623171679694215690971693339 / 131362987122535807501262400 := by
  decide +kernel

/-- `y = (4 − π⁺)/(4 + π⁺)` with `π⁺ = 3.14159265358979323847`. -/
def YPI : ℚ := (4 - 314159265358979323847 / 10 ^ 20) / (4 + 314159265358979323847 / 10 ^ 20)

/-- Five terms of the series of `log((1 + y)/(1 − y)) = log(4/π⁺)`. -/
def LPI : ℚ := 2 * (YPI + YPI ^ 3 / 3 + YPI ^ 5 / 5 + YPI ^ 7 / 7 + YPI ^ 9 / 9)

/-- `LPI ≤ log(4/π)`. -/
theorem log_four_div_pi_ge : (LPI : ℝ) ≤ Real.log (4 / Real.pi) := by
  have hpi := Real.pi_lt_d20
  have hpi0 := Real.pi_pos
  set PH : ℝ := 314159265358979323847 / 10 ^ 20 with hPH
  have hPHpi : Real.pi ≤ PH := by rw [hPH]; norm_num at hpi ⊢; linarith
  set y : ℝ := (4 - PH) / (4 + PH) with hy
  have hPH4 : PH < 4 := by rw [hPH]; norm_num
  have hPH0 : 0 < PH := by rw [hPH]; norm_num
  have hy0 : 0 ≤ y := by rw [hy]; apply div_nonneg <;> linarith
  have hy1 : y < 1 := by rw [hy, div_lt_one (by linarith)]; linarith
  have habs : |y| < 1 := by rw [abs_of_nonneg hy0]; exact hy1
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have h1 : 1 + y = 8 / (4 + PH) := by rw [hy]; field_simp; ring
  have h2 : 1 - y = 2 * PH / (4 + PH) := by rw [hy]; field_simp; ring
  have hlog : Real.log (1 + y) - Real.log (1 - y) = Real.log (4 / PH) := by
    rw [← Real.log_div (by rw [h1]; positivity) (by rw [h2]; positivity), h1, h2]
    congr 1
    field_simp
    ring
  rw [hlog] at hs
  have hle := sum_le_hasSum (Finset.range 5) (fun j _ => by positivity) hs
  have hmono : Real.log (4 / PH) ≤ Real.log (4 / Real.pi) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hpi0 hPHpi)
  have hcast : (LPI : ℝ) = ∑ i ∈ Finset.range 5, 2 * (1 / (2 * (i : ℝ) + 1)) * y ^ (2 * i + 1) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    unfold LPI YPI
    rw [hy, hPH]
    push_cast
    ring
  rw [hcast]
  linarith

/-- **`K0L ≤ k(0)`** (`K0L = −5.3721934738`, true value `−5.37218342`): the anchor of the kernel lower bound `kLow`, whose
error enters the certificate's margin `λ = 0.007` only at order `10⁻⁵`. -/
theorem k0_ge : (K0L : ℝ) ≤ RH.Thesis.archKernel 0 := by
  rw [RH.Plans.DigammaFix.DigammaQuarter.archKernel_zero_closed]
  have hg := euler_le_dseq64
  rw [harmonic_64] at hg
  have hpi := Real.pi_lt_d20
  have hpi0 := Real.pi_pos
  have hl2 := Real.log_two_gt_d9
  -- log(64 + ½) = 6 log 2 + log(1 + 1/128)
  have h64 : Real.log ((64 : ℝ) + 1 / 2) = 6 * Real.log 2 + Real.log (1 + 1 / 128) := by
    rw [show (64 : ℝ) + 1 / 2 = 2 ^ 6 * (1 + 1 / 128) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast; ring
  have h128 := log_one_add_ge (show (0 : ℝ) ≤ 1 / 128 by norm_num)
  -- log π = 2 log 2 − log(4/π)
  have hlpi : Real.log Real.pi = 2 * Real.log 2 - Real.log (4 / Real.pi) := by
    rw [Real.log_div (by norm_num) hpi0.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hL := log_four_div_pi_ge
  rw [hlpi]
  rw [h64] at hg
  have hq : (K0L : ℚ) ≤ -(623171679694215690971693339 / 131362987122535807501262400 : ℚ)
      + 6931471803 / 10 ^ 10 + 2 / 257 - (314159265358979323847 / 10 ^ 20) / 2 + LPI := by
    unfold K0L LPI YPI; norm_num
  have hnum := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hnum
  norm_num at hg h128 hpi hl2 hnum ⊢
  linarith

end RH.OddPrimeTwo.Check

#print axioms RH.OddPrimeTwo.Check.log_one_add_ge
#print axioms RH.OddPrimeTwo.Check.euler_le_dseq64
#print axioms RH.OddPrimeTwo.Check.harmonic_64
#print axioms RH.OddPrimeTwo.Check.log_four_div_pi_ge
#print axioms RH.OddPrimeTwo.Check.k0_ge
