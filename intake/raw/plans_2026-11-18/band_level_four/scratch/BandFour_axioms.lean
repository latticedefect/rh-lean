import Vendor.Nov08.Lvl3Scalars
import Vendor.Whole.Nov18.SheetIdentity
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Mathlib

/-!
# The band reduction at `x = 4`: level 4 from one block inequality

The thesis band reduction `stability_band_of_finite` at `x = 4`, `T = 130`, `J = 150` with its four scalar hypotheses
(`hJ`, `hJh`, the far-floor loss `hδ`, the Schur condition `hS`) proved here, at `λ = 10⁻⁴⁰`. What is left is the block
`Block4`: `10⁻⁴⁰ ‖p‖² ≤ Q(p)` on the even polynomials of degree `< 300` on `[−log 2, log 2]`. From it: the whole Weil form is
nonnegative on every window of every level `1 < y ≤ 4`, hence `PFLevel 4`, the sheet excess at level 4, and the first case
`n = 3` of the widening step.
-/

set_option autoImplicit false

namespace RH.LevelFour.Band

open RiemannHypothesis.FiniteCertificate RiemannHypothesis.WindowL2 Finset

/-! ## Elementary bounds -/

theorem exp_two_hundredths_le : Real.exp (2 / 100) ≤ 10202014 / 10000000 := by
  refine (Real.exp_bound' (x := 2 / 100) (by norm_num) (by norm_num) (n := 4) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_onethirty_ge : (302 : ℝ) / 100 ≤ Real.log (130 / (2 * Real.pi)) := by
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  rw [Real.le_log_iff_exp_le (by positivity)]
  have he := Real.exp_one_lt_d9
  have h02 := exp_two_hundredths_le
  have hsplit : Real.exp (302 / 100) = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp (2 / 100) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  have h1 : Real.exp (302 / 100) ≤ 2.7182818286 * 2.7182818286 * 2.7182818286 * (10202014 / 10000000) := by
    rw [hsplit]
    have := Real.exp_pos 1
    have := Real.exp_pos (2 / 100)
    gcongr
  have h2 : (130 : ℝ) / (2 * 3.1416) ≤ 130 / (2 * Real.pi) := by gcongr
  have h3 : (2.7182818286 : ℝ) * 2.7182818286 * 2.7182818286 * (10202014 / 10000000) ≤ 130 / (2 * 3.1416) := by
    norm_num
  linarith

theorem log_onethirty_le : Real.log (130 / (2 * Real.pi)) ≤ 31 / 10 := by
  have hpi := Real.pi_gt_three
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h1 : 130 / (2 * Real.pi) ≤ 130 / (2 * 3) := by gcongr
  have h2 : (130 : ℝ) / (2 * 3) ≤ ∑ i ∈ range 14, (31 / 10 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [RH.LevelThree.Band.le_exp_of_sum (x := 31 / 10) (by norm_num) 14 h2]

/-! ## The kernel at `T = 130`, the comb mass at `x = 4`, the far floor -/

theorem archKernel_onethirty_ge : (29577 : ℝ) / 10000 ≤ RH.Thesis.archKernel 130 := by
  have h := RH.BerryKeating.Density.archKernel_sub_log_le (τ := 130) (by norm_num)
  have ht := RH.Plans.DigammaFix.ArchLogSharp.tailB_le (y := 130 / 2) (by norm_num)
  have hl := log_onethirty_ge
  have h1 := (abs_le.1 h).1
  have h2 : (4 : ℝ) / (130 / 2 - 3 / 4) + 1 / (32 * (130 / 2) ^ 2) ≤ 302 / 100 - 29577 / 10000 := by norm_num
  linarith

theorem archKernel_onethirty_le : RH.Thesis.archKernel 130 ≤ 31 / 10 + 17 / 130 := by
  have h := RH.Plans.DigammaFix.ArchLogSharp.archKernel_le_log_sharp (τ := 130) (by norm_num)
  linarith [log_onethirty_le]

theorem combMass_four :
    RiemannHypothesis.StabilityBand.combMass 4 =
      Real.log 2 * (Real.sqrt 2)⁻¹ + Real.log 3 * (Real.sqrt 3)⁻¹ + Real.log 2 * (Real.sqrt 4)⁻¹ := by
  unfold RiemannHypothesis.StabilityBand.combMass
  have hfl : ⌊(4 : ℝ)⌋₊ = 4 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [hfl]
  have h4 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three, h4]
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem combMass_le : RiemannHypothesis.StabilityBand.combMass 4 ≤ 14712 / 10000 := by
  rw [combMass_four, sqrt_four]
  have h2 := Real.log_two_lt_d9
  have h3 := RH.LevelThree.Band.log_three_le
  have hs2 : (Real.sqrt 2)⁻¹ ≤ 1000 / 1414 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith [RH.LevelThree.Band.sqrt_two_ge]
  have hs3 : (Real.sqrt 3)⁻¹ ≤ 1000 / 1732 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith [RH.LevelThree.Band.sqrt_three_ge]
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hi2 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  have hi3 : 0 ≤ (Real.sqrt 3)⁻¹ := by positivity
  calc Real.log 2 * (Real.sqrt 2)⁻¹ + Real.log 3 * (Real.sqrt 3)⁻¹ + Real.log 2 * (2 : ℝ)⁻¹
      ≤ 0.6931471808 * (1000 / 1414) + 10987 / 10000 * (1000 / 1732) + 0.6931471808 * (2 : ℝ)⁻¹ := by
        gcongr
    _ ≤ 14712 / 10000 := by norm_num

theorem combMass_nonneg : 0 ≤ RiemannHypothesis.StabilityBand.combMass 4 := by
  rw [combMass_four]
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  positivity

theorem farFloor_ge : (15 : ℝ) / 1000 ≤ RiemannHypothesis.StabilityBand.farFloor 4 130 := by
  unfold RiemannHypothesis.StabilityBand.farFloor
  have := archKernel_onethirty_ge
  have := combMass_le
  show (15 : ℝ) / 1000 ≤ RH.Thesis.archKernel 130 - 2 * RiemannHypothesis.StabilityBand.combMass 4
  linarith

theorem mbar_le : mbar 4 130 ≤ 9 := by
  unfold mbar
  have h1 := archKernel_onethirty_le
  have h0 := RH.Plans.DigammaFix.DigammaQuarter.archKernel_zero_gt_sharp
  have hc := combMass_le
  refine max_le ?_ ?_
  · show RH.Thesis.archKernel 130 - RH.Thesis.archKernel 0 ≤ 9
    norm_num at h0 h1; linarith
  · linarith

theorem mbar_nonneg : 0 ≤ mbar 4 130 :=
  (by have := combMass_nonneg; linarith : (0 : ℝ) ≤ 4 * RiemannHypothesis.StabilityBand.combMass 4).trans
    (le_max_right _ _)

/-! ## The half-width `log 2` and the Taylor tails -/

theorem halfWidth_four : halfWidth 4 = Real.log 2 := by
  unfold halfWidth
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring

theorem halfWidth_pos : 0 < halfWidth 4 := by
  rw [halfWidth_four]; exact Real.log_pos (by norm_num)

theorem halfWidth_le : halfWidth 4 ≤ 6931471808 / 10000000000 := by
  rw [halfWidth_four]; have := Real.log_two_lt_d9; norm_num at this ⊢; linarith

theorem sqrt_two_a_le : Real.sqrt (2 * halfWidth 4) ≤ 2 := by
  have h : 2 * halfWidth 4 ≤ 4 := by linarith [halfWidth_le]
  calc Real.sqrt (2 * halfWidth 4) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h
    _ = 2 := sqrt_four

set_option exponentiation.threshold 400 in
theorem tailCos_le : tailCos (halfWidth 4) 130 150 ≤ 1 / 10 ^ 27 := by
  unfold tailCos
  have ha := halfWidth_pos
  have hb := halfWidth_le
  have hs := sqrt_two_a_le
  have hpow : (130 * halfWidth 4) ^ (2 * 150) ≤ (9012 / 100 : ℝ) ^ (2 * 150) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hnum : (2 : ℝ) * (2 * (9012 / 100 : ℝ) ^ (2 * 150) / ((2 * 150).factorial : ℝ)) ≤ 1 / 10 ^ 27 := by
    norm_num [Nat.factorial]
  calc Real.sqrt (2 * halfWidth 4) * (2 * (130 * halfWidth 4) ^ (2 * 150) / ((2 * 150).factorial : ℝ))
      ≤ 2 * (2 * (9012 / 100 : ℝ) ^ (2 * 150) / ((2 * 150).factorial : ℝ)) := by gcongr
    _ ≤ 1 / 10 ^ 27 := hnum

theorem tailCos_nonneg : 0 ≤ tailCos (halfWidth 4) 130 150 := by
  unfold tailCos; have := halfWidth_pos; positivity

set_option exponentiation.threshold 400 in
theorem tailCosh_le : tailCosh (halfWidth 4) 150 ≤ 1 / 10 ^ 100 := by
  unfold tailCosh
  have ha := halfWidth_pos
  have hb := halfWidth_le
  have hs := sqrt_two_a_le
  have hpow : (halfWidth 4 / 2) ^ (2 * 150) ≤ (1 / 2 : ℝ) ^ (2 * 150) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hnum : (2 : ℝ) * (2 * (1 / 2 : ℝ) ^ (2 * 150) / ((2 * 150).factorial : ℝ)) ≤ 1 / 10 ^ 100 := by
    norm_num [Nat.factorial]
  calc Real.sqrt (2 * halfWidth 4) * (2 * (halfWidth 4 / 2) ^ (2 * 150) / ((2 * 150).factorial : ℝ))
      ≤ 2 * (2 * (1 / 2 : ℝ) ^ (2 * 150) / ((2 * 150).factorial : ℝ)) := by gcongr
    _ ≤ 1 / 10 ^ 100 := hnum

theorem tailCosh_nonneg : 0 ≤ tailCosh (halfWidth 4) 150 := by
  unfold tailCosh; have := halfWidth_pos; positivity

theorem coshBound_le : coshBound (halfWidth 4) ≤ 4 := by
  unfold coshBound
  have hs := sqrt_two_a_le
  have ha := halfWidth_pos
  have hb := halfWidth_le
  have hc : Real.cosh (halfWidth 4 / 2) ≤ 2 := by
    have h1 : Real.cosh (halfWidth 4 / 2) ≤ Real.cosh 1 := by
      rw [Real.cosh_le_cosh, abs_of_pos (by positivity), abs_one]; linarith
    have h2 : Real.cosh 1 ≤ 2 := by
      rw [Real.cosh_eq]
      have he := Real.exp_one_lt_d9
      have hi : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      linarith
    linarith
  calc Real.sqrt (2 * halfWidth 4) * Real.cosh (halfWidth 4 / 2) ≤ 2 * 2 := by gcongr
    _ = 4 := by norm_num

/-! ## The four scalar hypotheses at `x = 4`, `T = 130`, `J = 150`, `λ = 10⁻⁴⁰` -/

theorem hJ_four :
    ((130 : ℝ) * halfWidth 4) ^ 2 ≤ ((2 * ((150 : ℕ) : ℝ) + 1) * (2 * ((150 : ℕ) : ℝ) + 2) : ℝ) / 2 := by
  have ha := halfWidth_pos
  have hb := halfWidth_le
  have : ((130 : ℝ) * halfWidth 4) ^ 2 ≤ (9012 / 100) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  norm_num at this ⊢; linarith

theorem hJh_four :
    (halfWidth 4 / 2) ^ 2 ≤ ((2 * ((150 : ℕ) : ℝ) + 1) * (2 * ((150 : ℕ) : ℝ) + 2) : ℝ) / 2 := by
  have ha := halfWidth_pos
  have hb := halfWidth_le
  have : (halfWidth 4 / 2) ^ 2 ≤ 1 := by
    rw [sq]; nlinarith
  norm_num; linarith

theorem tailLoss_le : tailLoss (halfWidth 4) 4 130 150 ≤ 1 / 10 ^ 50 := by
  unfold tailLoss
  have hc := tailCos_le
  have hc0 := tailCos_nonneg
  have hm := mbar_le
  have hm0 := mbar_nonneg
  have hpi := Real.pi_gt_three
  calc 130 * tailCos (halfWidth 4) 130 150 ^ 2 * mbar 4 130 / Real.pi
      ≤ 130 * (1 / 10 ^ 27) ^ 2 * 9 / 3 := by gcongr
    _ ≤ 1 / 10 ^ 50 := by norm_num

theorem hδ_four : tailLoss (halfWidth 4) 4 130 150 ≤ RiemannHypothesis.StabilityBand.farFloor 4 130 := by
  linarith [tailLoss_le, farFloor_ge, (by norm_num : (1 : ℝ) / 10 ^ 50 ≤ 15 / 1000)]

theorem crossConst_le : crossConst (halfWidth 4) 4 130 150 ≤ 1 / 10 ^ 24 := by
  unfold crossConst
  have hb := coshBound_le
  have hb0 : 0 ≤ coshBound (halfWidth 4) := by unfold coshBound; have := halfWidth_pos; positivity
  have hh := tailCosh_le
  have hh0 := tailCosh_nonneg
  have hc := tailCos_le
  have hc0 := tailCos_nonneg
  have hs := sqrt_two_a_le
  have hm := mbar_le
  have hm0 := mbar_nonneg
  have hpi := Real.pi_gt_three
  calc 2 * coshBound (halfWidth 4) * tailCosh (halfWidth 4) 150
        + 130 * Real.sqrt (2 * halfWidth 4) * tailCos (halfWidth 4) 130 150 * mbar 4 130 / Real.pi
      ≤ 2 * 4 * (1 / 10 ^ 100) + 130 * 2 * (1 / 10 ^ 27) * 9 / 3 := by
        apply add_le_add
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) hh hh0 (by norm_num)
        · have hn : 0 ≤ 130 * Real.sqrt (2 * halfWidth 4) * tailCos (halfWidth 4) 130 150 * mbar 4 130 :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hc0) hm0
          calc 130 * Real.sqrt (2 * halfWidth 4) * tailCos (halfWidth 4) 130 150 * mbar 4 130 / Real.pi
              ≤ 130 * Real.sqrt (2 * halfWidth 4) * tailCos (halfWidth 4) 130 150 * mbar 4 130 / 3 :=
                div_le_div_of_nonneg_left hn (by norm_num) hpi.le
            _ ≤ 130 * 2 * (1 / 10 ^ 27) * 9 / 3 := by
                apply div_le_div_of_nonneg_right _ (by norm_num)
                exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hc hc0 (by norm_num))
                  hm hm0 (by norm_num)
    _ ≤ 1 / 10 ^ 24 := by norm_num

theorem crossConst_nonneg : 0 ≤ crossConst (halfWidth 4) 4 130 150 := by
  unfold crossConst
  have hb0 : 0 ≤ coshBound (halfWidth 4) := by unfold coshBound; have := halfWidth_pos; positivity
  have h1 := tailCosh_nonneg
  have h2 := tailCos_nonneg
  have h3 := mbar_nonneg
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb0) h1)
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) h2) h3) Real.pi_pos.le)

theorem hS_four :
    crossConst (halfWidth 4) 4 130 150 ^ 2 ≤
      (1 / 10 ^ 40) * (RiemannHypothesis.StabilityBand.farFloor 4 130 - tailLoss (halfWidth 4) 4 130 150) := by
  have hC := crossConst_le
  have hC0 := crossConst_nonneg
  have hf := farFloor_ge
  have ht := tailLoss_le
  have h1 : crossConst (halfWidth 4) 4 130 150 ^ 2 ≤ (1 / 10 ^ 24) ^ 2 := pow_le_pow_left₀ hC0 hC 2
  have h2 : (1 / 10 ^ 24 : ℝ) ^ 2 ≤ (1 / 10 ^ 40) * (15 / 1000 - 1 / 10 ^ 50) := by norm_num
  have h3 : (1 / 10 ^ 40 : ℝ) * (15 / 1000 - 1 / 10 ^ 50) ≤
      (1 / 10 ^ 40) * (RiemannHypothesis.StabilityBand.farFloor 4 130 - tailLoss (halfWidth 4) 4 130 150) := by
    gcongr
  linarith

/-! ## The door: level 4 from the block -/

/-- **The level-4 block**: `10⁻⁴⁰ ‖p‖² ≤ Q(p)` for every even polynomial `p` of degree `< 300` on `[−log 2, log 2]`, where `Q` is
the band head form at `x = 4`, `T = 130`. On the proof path it is the open input of `pfLevel_four_of_block`, the first case
`n = 3` of the widening step (`RH.Stitch.TransferStep.widen_core_ge_three`) read through the band reduction. -/
def Block4 : Prop :=
  ∀ p ∈ polySpace (halfWidth 4) 150, (1 / 10 ^ 40 : ℝ) * ‖p‖ ^ 2 ≤ quadForm 4 130 (halfWidth 4) p

/-- From the level-4 block, the whole Weil form (pole term included) is nonnegative on every window of every level
`1 < y ≤ 4`. On the proof path it is positivity at every level up to `4`, through the band reduction
`stability_band_of_finite` at `x = 4`, `T = 130`, `J = 150`. -/
theorem weilForm_nonneg_of_le_four_of_block (hK : Block4) {y : ℝ} (hy : 1 < y) (hy' : y ≤ 4) (g : ℝ → ℝ)
    (hg : RH.Thesis.IsWindow y g) : 0 ≤ RH.Thesis.weilForm y g :=
  stability_band_of_finite (x := 4) (T := 130) (by norm_num) (by norm_num) 150 (by norm_num) hJ_four hJh_four hK
    hδ_four hS_four y hy hy' g ⟨hg.smooth, hg.even, hg.support⟩

/-- From the level-4 block, photon-free positivity `PFLevel 4`. On the proof path it is `widen_core` at `n = 3`
(`widen_core_iff`), the first case of `widen_core_ge_three`. -/
theorem pfLevel_four_of_block (hK : Block4) : RH.Thesis.Transfer.PFLevel 4 :=
  fun g hg _ => weilForm_nonneg_of_le_four_of_block hK (by norm_num) le_rfl g hg

/-- From the level-4 block, the sheet excess at level 4: on every pole-free window of level 4 the `ℚ(i)` form is at least its
sheet correction. On the proof path it is the case `n = 4` of the open input of `riemannHypothesis_of_sheetExcess`. -/
theorem sheetExcess_four_of_block (hK : Block4) : RH.Connect.SheetIdentity.SheetExcess 4 := by
  have h := (RH.Connect.SheetIdentity.pfLevel_iff_sheetExcess 4).1 (pfLevel_four_of_block hK)
  simpa using h

/-- From the level-4 block, the widening step at `n = 3`: `weilForm 3 ≥ 0` on pole-free windows of level 4. On the proof path it
is the first case of the open statement `RH.Stitch.TransferStep.widen_core_ge_three`. -/
theorem widen_core_three_of_block (hK : Block4) :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((3 : ℕ) + 1 : ℝ) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ RH.Thesis.weilForm ((3 : ℕ) : ℝ) g :=
  (RH.Stitch.TransferStep.widen_core_iff (n := 3) (by norm_num)).2 (by
    have h := pfLevel_four_of_block hK
    norm_num; exact h)

end RH.LevelFour.Band
#print axioms RH.LevelFour.Band.hS_four
#print axioms RH.LevelFour.Band.hδ_four
#print axioms RH.LevelFour.Band.farFloor_ge
#print axioms RH.LevelFour.Band.weilForm_nonneg_of_le_four_of_block
#print axioms RH.LevelFour.Band.pfLevel_four_of_block
#print axioms RH.LevelFour.Band.sheetExcess_four_of_block
#print axioms RH.LevelFour.Band.widen_core_three_of_block
