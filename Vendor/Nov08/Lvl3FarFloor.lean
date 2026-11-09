-- VENDORED from intake/raw/plans_2026-11-08/level_three/kernel_block/KernelBlock/FarFloor.lean@9fa08b72 (whole file; commit 9fa08b72, the kernel check of the 70 x 70 block, module FarFloor): the module laid out at Gate A as Plans.Nov08.Lvl3FarFloor, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Vendor.Nov08.Lvl3StabilityBand
import Theorems.Thm_RH_Thesis_CC_hasSum_termK
import Theorems.Thm_RH_ArchEnclosure_tail_enclosure
import Theorems.Thm_RH_Plans_DigammaFix_DigammaQuarter_archKernel_zero_closed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# The far floor `μ = farFloor (7/2) 70` from below

`farFloor_seventy_ge : 0.161783327270 ≤ farFloor (7/2) 70`.

Why: `μ` multiplies `‖p‖²` in the level-3 block's quadratic form (`M_jk = 2M₀_jM₀_k + μG_jk + …`), so the kernel check of the
`70 × 70` positivity certificate takes `μ` from below only; this is that input.

Route. `μ = k(70) − 2(log 2/√2 + log 3/√3)` and `k(70) = k(0) + Σₙ termK n 70` (sealed `hasSum_termK`), with the sealed closed
form `k(0) = −γ − π/2 − 3 log 2 − log π` (`archKernel_zero_closed`).
* `Σₙ termK n 70`: the head `n < 2000` as one exact rational evaluated by the kernel (`headQ_ge`), the tail `n ≥ 2000` from below
  by the sealed `tail_enclosure` at `u = 35²`, `v = 0` (`eTerm 1225 0 n = termK n 70`).
* `γ ≤ g(1024)`, `g(n) = H_n − log n − 1/(2n) + 1/(12n²)`: `g` decreases (`g(n) − g(n+1) ≥ 0` from
  `log(1 + 1/n) ≥ 2x + 2x³/3`, `x = 1/(2n+1)`, and the identity in `gSeq_succ_le`) and tends to `γ`.
* `log 2`, `log (3/2)`, `log (P/3)` (`P` the upper bound of `Real.pi_lt_d20`) two-sided from the series of `log (1 + a⁻¹)` in
  `1/(2a+1)` with a geometric tail; `1/√2`, `1/√3` from above by squaring.
-/

set_option autoImplicit false

namespace RH.LevelThree.KernelBlock

open Finset Filter Topology

/-! ## `log (1 + a⁻¹)` between a partial sum and a partial sum plus a geometric tail -/

theorem sum_le_log_one_add_inv {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) ≤ Real.log (1 + a⁻¹) :=
  sum_le_hasSum (range K) (fun k _ => by positivity) (Real.hasSum_log_one_add_inv ha)

theorem log_one_add_inv_le {a : ℝ} (ha : 0 < a) (K : ℕ) :
    Real.log (1 + a⁻¹) ≤ ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1)
      + 2 * (1 / (2 * (K : ℝ) + 1)) * (1 / (2 * a + 1)) ^ (2 * K + 1) / (1 - (1 / (2 * a + 1)) ^ 2) := by
  have h := Real.hasSum_log_one_add_inv ha
  set x : ℝ := 1 / (2 * a + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  have hx2 : x ^ 2 < 1 := by nlinarith
  have ht := (hasSum_nat_add_iff' K).mpr h
  set c : ℝ := 2 * (1 / (2 * (K : ℝ) + 1)) * x ^ (2 * K + 1) with hc
  have hg : HasSum (fun k : ℕ => c * (x ^ 2) ^ k) (c * (1 - x ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hx2).mul_left _
  have hle : ∀ k : ℕ, (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * x ^ (2 * (k + K) + 1)
      ≤ c * (x ^ 2) ^ k := by
    intro k
    have hp : x ^ (2 * (k + K) + 1) = x ^ (2 * K + 1) * (x ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [hp, hc]
    have h1 : 1 / (2 * ((k + K : ℕ) : ℝ) + 1) ≤ 1 / (2 * (K : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      push_cast
      linarith
    have h2 : 0 ≤ x ^ (2 * K + 1) * (x ^ 2) ^ k := by positivity
    nlinarith
  have := hasSum_le hle ht hg
  have e : c / (1 - x ^ 2) = c * (1 - x ^ 2)⁻¹ := div_eq_mul_inv _ _
  linarith

/-! ## `log 2`, `log 3`, `log π` -/

theorem log_two_mem :
    (34657359027997265407 / 50000000000000000000 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ 69314718055994530943 / 100000000000000000000 := by
  have e : Real.log 2 = Real.log (1 + (1 : ℝ)⁻¹) := by norm_num
  have h1 := sum_le_log_one_add_inv (a := 1) one_pos 17
  have h2 := log_one_add_inv_le (a := 1) one_pos 17
  rw [← e] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem log_three_le : Real.log 3 ≤ 109861228866810969141 / 100000000000000000000 := by
  have e : Real.log (3 / 2) = Real.log (1 + (2 : ℝ)⁻¹) := by norm_num
  have h2 := log_one_add_inv_le (a := 2) two_pos 12
  rw [← e] at h2
  norm_num [Finset.sum_range_succ] at h2
  have hm : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have := log_two_mem.2
  linarith

theorem pi_lt : Real.pi < 314159265358979323847 / 10 ^ 20 := by
  have := Real.pi_lt_d20
  norm_num at this ⊢
  exact this

theorem log_pi_le :
    Real.log Real.pi ≤ 109861228866810969141 / 100000000000000000000 + 1152939929532262069 / 25000000000000000000 := by
  have hP : Real.log Real.pi ≤ Real.log (314159265358979323847 / 10 ^ 20) :=
    Real.log_le_log Real.pi_pos pi_lt.le
  have ha : (0 : ℝ) < 3 / (314159265358979323847 / 10 ^ 20 - 3) := by norm_num
  have e : Real.log ((314159265358979323847 / 10 ^ 20) / 3) =
      Real.log (1 + (3 / (314159265358979323847 / 10 ^ 20 - 3) : ℝ)⁻¹) := by norm_num
  have h2 := log_one_add_inv_le ha 6
  rw [← e] at h2
  norm_num [Finset.sum_range_succ] at h2
  have hm : Real.log (314159265358979323847 / 10 ^ 20) =
      Real.log 3 + Real.log ((314159265358979323847 / 10 ^ 20) / 3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have := log_three_le
  norm_num at hP hm
  linarith

/-! ## The comb mass at `x = 7/2` -/

theorem combMass_seven_halves :
    RiemannHypothesis.StabilityBand.combMass (7 / 2) =
      Real.log 2 * (Real.sqrt 2)⁻¹ + Real.log 3 * (Real.sqrt 3)⁻¹ := by
  unfold RiemannHypothesis.StabilityBand.combMass
  have hfl : ⌊(7 / 2 : ℝ)⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [hfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

theorem inv_sqrt_two_le : (Real.sqrt 2)⁻¹ ≤ 70710678118654752441 / 100000000000000000000 := by
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  exact Real.le_sqrt_of_sq_le (by norm_num)

theorem inv_sqrt_three_le : (Real.sqrt 3)⁻¹ ≤ 14433756729740644113 / 25000000000000000000 := by
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  exact Real.le_sqrt_of_sq_le (by norm_num)

theorem two_combMass_le :
    2 * RiemannHypothesis.StabilityBand.combMass (7 / 2) ≤ 28110329308295939327 / 12500000000000000000 := by
  rw [combMass_seven_halves]
  have h2 := log_two_mem.2
  have h3 := log_three_le
  have hs2 := inv_sqrt_two_le
  have hs3 := inv_sqrt_three_le
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hi2 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  have hi3 : 0 ≤ (Real.sqrt 3)⁻¹ := by positivity
  calc 2 * (Real.log 2 * (Real.sqrt 2)⁻¹ + Real.log 3 * (Real.sqrt 3)⁻¹)
      ≤ 2 * (69314718055994530943 / 100000000000000000000 * (70710678118654752441 / 100000000000000000000)
          + 109861228866810969141 / 100000000000000000000 * (14433756729740644113 / 25000000000000000000)) := by
        gcongr
    _ ≤ 28110329308295939327 / 12500000000000000000 := by norm_num

/-! ## `γ ≤ H₁₀₂₄ − log 1024 − 1/2048 + 1/(12·1024²)` -/

/-- `g(n) = H_n − log n − 1/(2n) + 1/(12n²)`; for `n ≥ 1` it decreases to `γ`, so `γ ≤ g(n)`: the upper bound of `γ` in
`k(0)`. -/
noncomputable def gSeq (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - 1 / (2 * (n : ℝ)) + 1 / (12 * (n : ℝ) ^ 2)

theorem gSeq_succ_le (n : ℕ) (hn : 1 ≤ n) : gSeq (n + 1) ≤ gSeq n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hlog : Real.log ((n : ℝ) + 1) = Real.log n + Real.log (1 + (n : ℝ)⁻¹) := by
    rw [← Real.log_mul hpos.ne' (by positivity)]
    congr 1
    field_simp
  have hb : 2 * (1 / (2 * (n : ℝ) + 1)) + 2 * (1 / 3) * (1 / (2 * (n : ℝ) + 1)) ^ 3
      ≤ Real.log (1 + (n : ℝ)⁻¹) := by
    have := sum_le_log_one_add_inv hpos 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    norm_num at this ⊢
    linarith
  have key : 1 / (2 * (n : ℝ)) + 1 / (2 * ((n : ℝ) + 1)) - 1 / (12 * (n : ℝ) ^ 2) + 1 / (12 * ((n : ℝ) + 1) ^ 2)
      ≤ 2 * (1 / (2 * (n : ℝ) + 1)) + 2 * (1 / 3) * (1 / (2 * (n : ℝ) + 1)) ^ 3 := by
    have e : 2 * (1 / (2 * (n : ℝ) + 1)) + 2 * (1 / 3) * (1 / (2 * (n : ℝ) + 1)) ^ 3
        - (1 / (2 * (n : ℝ)) + 1 / (2 * ((n : ℝ) + 1)) - 1 / (12 * (n : ℝ) ^ 2) + 1 / (12 * ((n : ℝ) + 1) ^ 2))
        = ((2 * (n : ℝ) + 1) ^ 2 + 1) / (24 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 3) := by
      field_simp
      ring
    have : 0 ≤ ((2 * (n : ℝ) + 1) ^ 2 + 1) / (24 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 3) := by
      positivity
    linarith
  have hinv : ((n : ℝ) + 1)⁻¹ = 2 * (1 / (2 * ((n : ℝ) + 1))) := by field_simp
  unfold gSeq
  rw [harmonic_succ]
  push_cast
  rw [hlog, hinv]
  linarith

theorem tendsto_gSeq : Tendsto (fun m : ℕ => gSeq (m + 1)) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have h1 : Tendsto (fun m : ℕ => (harmonic (m + 1) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h3 := (h1.sub (h2.const_mul (1 / 2))).add ((h2.pow 2).const_mul (1 / 12))
  rw [show Real.eulerMascheroniConstant - 1 / 2 * 0 + 1 / 12 * 0 ^ 2 = Real.eulerMascheroniConstant by ring] at h3
  refine h3.congr (fun m => ?_)
  have e1 : (1 : ℝ) / (2 * ((m : ℝ) + 1)) = 1 / 2 * (1 / ((m : ℝ) + 1)) := by rw [one_div_mul_one_div]
  have e2 : (1 : ℝ) / (12 * ((m : ℝ) + 1) ^ 2) = 1 / 12 * (1 / ((m : ℝ) + 1)) ^ 2 := by
    rw [div_pow, one_pow, one_div_mul_one_div]
  unfold gSeq
  push_cast
  rw [e1, e2]

theorem gamma_le_gSeq (n : ℕ) (hn : 1 ≤ n) : Real.eulerMascheroniConstant ≤ gSeq n := by
  have hanti : Antitone (fun m : ℕ => gSeq (m + 1)) :=
    antitone_nat_of_succ_le (fun m => gSeq_succ_le (m + 1) (by omega))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact hanti.le_of_tendsto tendsto_gSeq m

set_option maxRecDepth 100000 in
theorem harmonic_1024_le : harmonic 1024 ≤ (375458783613906691669 / 50000000000000000000 : ℚ) := by
  decide +kernel

theorem gamma_le : Real.eulerMascheroniConstant ≤ 57721566490154045251 / 100000000000000000000 := by
  have h := gamma_le_gSeq 1024 (by norm_num)
  have hH : ((harmonic 1024 : ℚ) : ℝ) ≤ ((375458783613906691669 / 50000000000000000000 : ℚ) : ℝ) :=
    Rat.cast_le.mpr harmonic_1024_le
  have hc : ((375458783613906691669 / 50000000000000000000 : ℚ) : ℝ) = 375458783613906691669 / 50000000000000000000 := by
    norm_num
  rw [hc] at hH
  have hlog : Real.log ((1024 : ℕ) : ℝ) = 10 * Real.log 2 := by
    rw [show ((1024 : ℕ) : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
  have h2 := log_two_mem.1
  unfold gSeq at h
  rw [hlog] at h
  have c1 : (1 / (2 * ((1024 : ℕ) : ℝ)) : ℝ) = 1 / 2048 := by norm_num
  have c2 : (1 / (12 * ((1024 : ℕ) : ℝ) ^ 2) : ℝ) = 1 / 12582912 := by norm_num
  rw [c1, c2] at h
  linarith

/-! ## `Σₙ termK n 70 = k(70) − k(0)` from below: exact head `n < 2000`, sealed tail enclosure -/

/-- `termK n 70` in `ℚ`. -/
def termQ (n : ℕ) : ℚ :=
  1 / ((n : ℚ) + 1 / 4) - ((n : ℚ) + 1 / 4) / (((n : ℚ) + 1 / 4) ^ 2 + (70 / 2) ^ 2)

/-- `Σ_{n<N} termK n 70` in `ℚ`. -/
def headQ (N : ℕ) : ℚ := ∑ n ∈ Finset.range N, termQ n

set_option maxRecDepth 100000 in
theorem headQ_ge : (155652799026718750327 / 20000000000000000000 : ℚ) ≤ headQ 2000 := by
  decide +kernel

theorem termQ_cast (n : ℕ) : ((termQ n : ℚ) : ℝ) = RH.Thesis.CC.termK n 70 := by
  unfold termQ RH.Thesis.CC.termK
  push_cast
  ring

theorem headQ_cast (N : ℕ) : ((headQ N : ℚ) : ℝ) = ∑ n ∈ range N, RH.Thesis.CC.termK n 70 := by
  unfold headQ
  rw [Rat.cast_sum]
  exact Finset.sum_congr rfl (fun n _ => termQ_cast n)

theorem eTerm_eq_termK (n : ℕ) : RH.ArchEnclosure.eTerm 1225 0 n = RH.Thesis.CC.termK n 70 := by
  unfold RH.ArchEnclosure.eTerm RH.Thesis.CC.termK
  have hA : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  rw [add_zero, sq, div_mul_eq_div_div, div_self hA.ne', ← sq]
  norm_num

theorem tailLo_ge :
    (7656991231793583 / 50000000000000000000 : ℝ) ≤ RH.ArchEnclosure.tailLo ((2000 : ℕ) - 19 / 4) 1225 0 := by
  unfold RH.ArchEnclosure.tailLo RH.ArchEnclosure.Q1 RH.ArchEnclosure.Q2 RH.ArchEnclosure.Q3 RH.ArchEnclosure.Q4
  norm_num

theorem sum_termK_ge :
    (155652799026718750327 / 20000000000000000000 + 7656991231793583 / 50000000000000000000 : ℝ)
      ≤ RH.Thesis.archKernel 70 - RH.Thesis.archKernel 0 := by
  have hs := RH.Thesis.CC.hasSum_termK 70
  have hsplit := hs.summable.sum_add_tsum_nat_add 2000
  rw [hs.tsum_eq] at hsplit
  obtain ⟨-, hlo, -⟩ := RH.ArchEnclosure.tail_enclosure 2000 (by norm_num) 1225 0 le_rfl (by norm_num)
  have htail : ∑' i : ℕ, RH.ArchEnclosure.eTerm 1225 0 (i + 2000) = ∑' i : ℕ, RH.Thesis.CC.termK (i + 2000) 70 :=
    tsum_congr (fun i => eTerm_eq_termK (i + 2000))
  rw [htail] at hlo
  have hq : ((155652799026718750327 / 20000000000000000000 : ℚ) : ℝ) ≤ ((headQ 2000 : ℚ) : ℝ) := by
    exact_mod_cast headQ_ge
  rw [headQ_cast] at hq
  push_cast at hq
  have := tailLo_ge
  linarith

/-! ## The far floor -/

/-- **`0.161783327270 ≤ farFloor (7/2) 70`.** `μ = farFloor (7/2) 70` is the coefficient of `‖p‖²` in the level-3 block's
quadratic form, so the kernel check of the `70 × 70` positivity certificate takes this lower bound as input. -/
theorem farFloor_seventy_ge :
    (161783327270 / 10 ^ 12 : ℝ) ≤ RiemannHypothesis.StabilityBand.farFloor (7 / 2) 70 := by
  unfold RiemannHypothesis.StabilityBand.farFloor
  show (161783327270 / 10 ^ 12 : ℝ) ≤ RH.Thesis.archKernel 70 - 2 * RiemannHypothesis.StabilityBand.combMass (7 / 2)
  have hk0 := RH.Plans.DigammaFix.DigammaQuarter.archKernel_zero_closed
  have hS := sum_termK_ge
  have hγ := gamma_le
  have hpi := pi_lt
  have hl2 := log_two_mem.2
  have hlpi := log_pi_le
  have hcm := two_combMass_le
  norm_num at hpi ⊢
  linarith

end RH.LevelThree.KernelBlock
