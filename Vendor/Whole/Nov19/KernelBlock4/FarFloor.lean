-- VENDORED from intake/raw/plans_2026-11-19/block4_kernel/KernelBlock4/FarFloor.lean@b0b596db5 (whole file, sealed as it is; source sha256 78c9562b59af4ced82c1672eee82b7282e9f20b0c054bec6cf86eed30b359fdc): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Nov08.Lvl3FarFloor

/-!
# The far floor `μ = farFloor 4 130` from below

`farFloor_onethirty_ge : 0.08768139331384 ≤ farFloor 4 130`.

`μ` multiplies `‖p‖²` in the level-4 block's quadratic form, so the kernel check of the `150 × 150` positivity certificate takes
`μ` from below only; this is that input. The block's smallest eigenvalue is about `3.2·10⁻¹³`, so the bound has to be within a
few `10⁻¹⁴` of `μ = 0.0876813933138508…`; the route below leaves `7.6·10⁻¹⁵`, most of it from `γ`.

Route (the level-3 `FarFloor`'s, at `x = 4`, `T = 130`). `μ = k(130) − 2(log 2/√2 + log 3/√3 + log 2/2)` (the tooth `n = 4`,
`Λ(4)/√4`, joins the comb at `x = 4`) and `k(130) = k(0) + Σₙ termK n 130` (sealed `hasSum_termK`), with the sealed closed form
`k(0) = −γ − π/2 − 3 log 2 − log π` (`archKernel_zero_closed`).
* `Σₙ termK n 130`: the head `n < 8000` as one exact rational evaluated by the kernel (`headQ_ge`), the tail `n ≥ 8000` from below
  by the sealed `tail_enclosure` at `u = 65²`, `v = 0`.
* `γ`, `π`, `log 2`, `log 3`, `log π`, `1/√2`, `1/√3`: the level-3 bounds (`gamma_le`, `pi_lt`, `log_two_mem`, `log_three_le`,
  `log_pi_le`, `inv_sqrt_two_le`, `inv_sqrt_three_le`), used as they are.
Constants from `farfloor4_constants.py`.
-/

set_option autoImplicit false

namespace RH.LevelFour.KernelBlock

open Finset Filter Topology
open RH.LevelThree.KernelBlock (log_two_mem log_three_le pi_lt log_pi_le inv_sqrt_two_le inv_sqrt_three_le gamma_le)

/-! ## The comb mass at `x = 4` -/

theorem combMass_four :
    RiemannHypothesis.StabilityBand.combMass 4 =
      Real.log 2 * (Real.sqrt 2)⁻¹ + Real.log 3 * (Real.sqrt 3)⁻¹ + Real.log 2 * (1 / 2) := by
  unfold RiemannHypothesis.StabilityBand.combMass
  have hfl : ⌊(4 : ℝ)⌋₊ = 4 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [hfl]
  have h4 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have hr4 : ((4 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 2 := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
  rw [h4]
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

theorem two_combMass_four_le :
    2 * RiemannHypothesis.StabilityBand.combMass 4 ≤ 29419735252236204555883061 / 10 ^ 25 := by
  rw [combMass_four]
  have h2 := log_two_mem.2
  have h3 := log_three_le
  have hs2 := inv_sqrt_two_le
  have hs3 := inv_sqrt_three_le
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hi2 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  have hi3 : 0 ≤ (Real.sqrt 3)⁻¹ := by positivity
  calc 2 * (Real.log 2 * (Real.sqrt 2)⁻¹ + Real.log 3 * (Real.sqrt 3)⁻¹ + Real.log 2 * (1 / 2))
      ≤ 2 * (69314718055994530943 / 100000000000000000000 * (70710678118654752441 / 100000000000000000000)
          + 109861228866810969141 / 100000000000000000000 * (14433756729740644113 / 25000000000000000000)
          + 69314718055994530943 / 100000000000000000000 * (1 / 2)) := by
        gcongr
    _ ≤ 29419735252236204555883061 / 10 ^ 25 := by norm_num

/-! ## `Σₙ termK n 130 = k(130) − k(0)` from below: exact head `n < 8000`, sealed tail enclosure -/

/-- `termK n 130` in `ℚ`. -/
def termQ (n : ℕ) : ℚ :=
  1 / ((n : ℚ) + 1 / 4) - ((n : ℚ) + 1 / 4) / (((n : ℚ) + 1 / 4) ^ 2 + (130 / 2) ^ 2)

/-- `Σ_{n<N} termK n 130` in `ℚ`. -/
def headQ (N : ℕ) : ℚ := ∑ n ∈ Finset.range N, termQ n

set_option maxRecDepth 1000000 in
theorem headQ_ge : (16803610657954569473471937 / 2000000000000000000000000 : ℚ) ≤ headQ 8000 := by
  decide +kernel

theorem termQ_cast (n : ℕ) : ((termQ n : ℚ) : ℝ) = RH.Thesis.CC.termK n 130 := by
  unfold termQ RH.Thesis.CC.termK
  push_cast
  ring

theorem headQ_cast (N : ℕ) : ((headQ N : ℚ) : ℝ) = ∑ n ∈ range N, RH.Thesis.CC.termK n 130 := by
  unfold headQ
  rw [Rat.cast_sum]
  exact Finset.sum_congr rfl (fun n _ => termQ_cast n)

theorem eTerm_eq_termK (n : ℕ) : RH.ArchEnclosure.eTerm 4225 0 n = RH.Thesis.CC.termK n 130 := by
  unfold RH.ArchEnclosure.eTerm RH.Thesis.CC.termK
  have hA : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  rw [add_zero, sq, div_mul_eq_div_div, div_self hA.ne', ← sq]
  norm_num

theorem tailLo_ge :
    (330087858520629109727 / 10 ^ 25 : ℝ) ≤ RH.ArchEnclosure.tailLo ((8000 : ℕ) - 19 / 4) 4225 0 := by
  unfold RH.ArchEnclosure.tailLo RH.ArchEnclosure.Q1 RH.ArchEnclosure.Q2 RH.ArchEnclosure.Q3 RH.ArchEnclosure.Q4
  norm_num

theorem sum_termK_ge :
    (16803610657954569473471937 / 2000000000000000000000000 + 330087858520629109727 / 10 ^ 25 : ℝ)
      ≤ RH.Thesis.archKernel 130 - RH.Thesis.archKernel 0 := by
  have hs := RH.Thesis.CC.hasSum_termK 130
  have hsplit := hs.summable.sum_add_tsum_nat_add 8000
  rw [hs.tsum_eq] at hsplit
  obtain ⟨-, hlo, -⟩ := RH.ArchEnclosure.tail_enclosure 8000 (by norm_num) 4225 0 le_rfl (by norm_num)
  have htail : ∑' i : ℕ, RH.ArchEnclosure.eTerm 4225 0 (i + 8000) = ∑' i : ℕ, RH.Thesis.CC.termK (i + 8000) 130 :=
    tsum_congr (fun i => eTerm_eq_termK (i + 8000))
  rw [htail] at hlo
  have hq : ((16803610657954569473471937 / 2000000000000000000000000 : ℚ) : ℝ) ≤ ((headQ 8000 : ℚ) : ℝ) := by
    exact_mod_cast headQ_ge
  rw [headQ_cast] at hq
  push_cast at hq
  have := tailLo_ge
  linarith

/-! ## The far floor -/

/-- **`0.08768139331384 ≤ farFloor 4 130`.** `μ = farFloor 4 130` is the coefficient of `‖p‖²` in the level-4 block's quadratic
form, so the kernel check of the `150 × 150` positivity certificate takes this lower bound as input. -/
theorem farFloor_onethirty_ge :
    (8768139331384 / 10 ^ 14 : ℝ) ≤ RiemannHypothesis.StabilityBand.farFloor 4 130 := by
  unfold RiemannHypothesis.StabilityBand.farFloor
  show (8768139331384 / 10 ^ 14 : ℝ) ≤ RH.Thesis.archKernel 130 - 2 * RiemannHypothesis.StabilityBand.combMass 4
  have hk0 := RH.Plans.DigammaFix.DigammaQuarter.archKernel_zero_closed
  have hS := sum_termK_ge
  have hγ := gamma_le
  have hpi := pi_lt
  have hl2 := log_two_mem.2
  have hlpi := log_pi_le
  have hcm := two_combMass_four_le
  norm_num at hpi ⊢
  linarith

end RH.LevelFour.KernelBlock
