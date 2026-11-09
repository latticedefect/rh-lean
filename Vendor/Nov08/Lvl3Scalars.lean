-- VENDORED from intake/raw/plans_2026-11-08/level_three/band_port/Scalars.lean@33fa581e (whole file; commit 33fa581e, the five scalar hypotheses of the band reduction at x = 7/2, T = 70, J = 70): the module laid out at Gate A as Plans.Nov08.Lvl3Scalars, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Vendor.Nov08.Lvl3FiniteCertificate
import Definitions.Def_RH_Thesis_Transfer
import Theorems.Thm_RH_BerryKeating_Density_archKernel_sub_log_le
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_tailB_le
import Theorems.Thm_RH_Plans_DigammaFix_DigammaQuarter_archKernel_zero_gt_sharp
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_archKernel_le_log_sharp
import Mathlib

/-!
# Scalars: the band certificate's scalar hypotheses, kernel-checked

Tom: "Kernel-check them".

The thesis's `stability_band_of_finite` at `x = 7/2` takes six hypotheses. Five are inequalities between explicit constants; this
file proves them in the kernel at `T = 70`, `J = 70`, `λ = 8·10⁻¹¹` (below the certified `8.649·10⁻¹¹`): `hlam`, `hJ`, `hJh`
(`hJ_seventy`, `hJh_seventy`), the far-floor loss `hδ` (`hδ_seventy`) and the Schur condition `hS` (`hS_seventy`). The kernel bound
they need, `k(70) ≥ 2.283`, comes from the sealed `archKernel_sub_log_le` and `tailB_le`; `log 2`, `π`, `e` from Mathlib; `log 3`,
`log 3.5` and `exp 0.4`, `exp 2.5` from the exponential series. So `PFLevel 3`, the DAG's photon-free positivity at level 3, rests on
the one remaining hypothesis, the `70 × 70` block (`pfLevel_three_of_block`).

Intake (not built). Compile after the port (`sh band_port/build.sh`):
`lake env sh -c 'LEAN_PATH=$LEAN_PATH:.lake/band_port_scratch lean -R intake/raw/plans_2026-11-08/level_three/band_port intake/raw/plans_2026-11-08/level_three/band_port/Scalars.lean'`.
-/

set_option autoImplicit false

namespace RH.LevelThree.Band

open RiemannHypothesis.FiniteCertificate RiemannHypothesis.WindowL2 Finset

/-! ## Elementary bounds -/

theorem le_exp_of_sum {x c : ℝ} (hx : 0 ≤ x) (n : ℕ) (h : c ≤ ∑ i ∈ range n, x ^ i / (i.factorial : ℝ)) :
    c ≤ Real.exp x :=
  h.trans (Real.sum_le_exp_of_nonneg hx n)

theorem log_seven_halves_le : Real.log (7 / 2) ≤ 1254 / 1000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  exact le_exp_of_sum (by norm_num) 12 (by norm_num [Finset.sum_range_succ, Nat.factorial])

theorem log_three_le : Real.log 3 ≤ 10987 / 10000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  exact le_exp_of_sum (by norm_num) 14 (by norm_num [Finset.sum_range_succ, Nat.factorial])

theorem exp_four_tenths_le : Real.exp (4 / 10) ≤ 149183 / 100000 := by
  refine (Real.exp_bound' (x := 4 / 10) (by norm_num) (by norm_num) (n := 6) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_seventy_ge : (24 : ℝ) / 10 ≤ Real.log (70 / (2 * Real.pi)) := by
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  rw [Real.le_log_iff_exp_le (by positivity)]
  have he := Real.exp_one_lt_d9
  have h04 := exp_four_tenths_le
  have hsplit : Real.exp (24 / 10) = Real.exp 1 * Real.exp 1 * Real.exp (4 / 10) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h1 : Real.exp (24 / 10) ≤ 2.7182818286 * 2.7182818286 * (149183 / 100000) := by
    rw [hsplit]
    have := Real.exp_pos 1
    have := Real.exp_pos (4 / 10)
    gcongr
  have h2 : (70 : ℝ) / (2 * 3.1416) ≤ 70 / (2 * Real.pi) := by gcongr
  have h3 : (2.7182818286 : ℝ) * 2.7182818286 * (149183 / 100000) ≤ 70 / (2 * 3.1416) := by norm_num
  linarith

theorem log_seventy_le : Real.log (70 / (2 * Real.pi)) ≤ 25 / 10 := by
  have hpi := Real.pi_gt_three
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h1 : 70 / (2 * Real.pi) ≤ 70 / (2 * 3) := by gcongr
  have h2 : (70 : ℝ) / (2 * 3) ≤ ∑ i ∈ range 10, (25 / 10 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [le_exp_of_sum (x := 25 / 10) (by norm_num) 10 h2]

theorem sqrt_two_ge : (1414 : ℝ) / 1000 ≤ Real.sqrt 2 :=
  Real.le_sqrt_of_sq_le (by norm_num)

theorem sqrt_three_ge : (1732 : ℝ) / 1000 ≤ Real.sqrt 3 :=
  Real.le_sqrt_of_sq_le (by norm_num)

/-! ## The kernel at `T = 70`, the comb mass, the far floor -/

theorem archKernel_seventy_ge : (2283 : ℝ) / 1000 ≤ RH.Thesis.archKernel 70 := by
  have h := RH.BerryKeating.Density.archKernel_sub_log_le (τ := 70) (by norm_num)
  have ht := RH.Plans.DigammaFix.ArchLogSharp.tailB_le (y := 70 / 2) (by norm_num)
  have hl := log_seventy_ge
  have h1 := (abs_le.1 h).1
  have h2 : (4 : ℝ) / (70 / 2 - 3 / 4) + 1 / (32 * (70 / 2) ^ 2) ≤ 24 / 10 - 2283 / 1000 := by norm_num
  linarith

theorem archKernel_seventy_le : RH.Thesis.archKernel 70 ≤ 25 / 10 + 17 / 70 := by
  have h := RH.Plans.DigammaFix.ArchLogSharp.archKernel_le_log_sharp (τ := 70) (by norm_num)
  linarith [log_seventy_le]

theorem rpow_neg_half {n : ℝ} (hn : 0 ≤ n) : n ^ (-(1 : ℝ) / 2) = (Real.sqrt n)⁻¹ := by
  rw [neg_div, Real.rpow_neg hn, Real.sqrt_eq_rpow]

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

theorem combMass_le : RiemannHypothesis.StabilityBand.combMass (7 / 2) ≤ 11246 / 10000 := by
  rw [combMass_seven_halves]
  have h2 := Real.log_two_lt_d9
  have h3 := log_three_le
  have hs2 : (Real.sqrt 2)⁻¹ ≤ 1000 / 1414 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith [sqrt_two_ge]
  have hs3 : (Real.sqrt 3)⁻¹ ≤ 1000 / 1732 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith [sqrt_three_ge]
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hi2 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  have hi3 : 0 ≤ (Real.sqrt 3)⁻¹ := by positivity
  calc Real.log 2 * (Real.sqrt 2)⁻¹ + Real.log 3 * (Real.sqrt 3)⁻¹
      ≤ 0.6931471808 * (1000 / 1414) + 10987 / 10000 * (1000 / 1732) := by gcongr
    _ ≤ 11246 / 10000 := by norm_num

theorem combMass_nonneg : 0 ≤ RiemannHypothesis.StabilityBand.combMass (7 / 2) := by
  rw [combMass_seven_halves]
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  positivity

theorem farFloor_ge : (338 : ℝ) / 10000 ≤ RiemannHypothesis.StabilityBand.farFloor (7 / 2) 70 := by
  unfold RiemannHypothesis.StabilityBand.farFloor
  have := archKernel_seventy_ge
  have := combMass_le
  show (338 : ℝ) / 10000 ≤ RH.Thesis.archKernel 70 - 2 * RiemannHypothesis.StabilityBand.combMass (7 / 2)
  linarith

theorem mbar_le : mbar (7 / 2) 70 ≤ 9 := by
  unfold mbar
  have h1 := archKernel_seventy_le
  have h0 := RH.Plans.DigammaFix.DigammaQuarter.archKernel_zero_gt_sharp
  have hc := combMass_le
  refine max_le ?_ ?_
  · show RH.Thesis.archKernel 70 - RH.Thesis.archKernel 0 ≤ 9
    norm_num at h0; linarith
  · linarith

theorem mbar_nonneg : 0 ≤ mbar (7 / 2) 70 :=
  (by have := combMass_nonneg; linarith : (0 : ℝ) ≤ 4 * RiemannHypothesis.StabilityBand.combMass (7 / 2)).trans
    (le_max_right _ _)

/-! ## The half-width and the Taylor tails -/

theorem halfWidth_pos : 0 < halfWidth (7 / 2) := by
  unfold halfWidth; have := Real.log_pos (by norm_num : (1 : ℝ) < 7 / 2); linarith

theorem halfWidth_le : halfWidth (7 / 2) ≤ 627 / 1000 := by
  unfold halfWidth; linarith [log_seven_halves_le]

theorem sqrt_two_a_le : Real.sqrt (2 * halfWidth (7 / 2)) ≤ 2 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith [halfWidth_le])

theorem tailCos_le : tailCos (halfWidth (7 / 2)) 70 70 ≤ 1 / 10 ^ 10 := by
  unfold tailCos
  have ha := halfWidth_pos
  have hb := halfWidth_le
  have hs := sqrt_two_a_le
  have hpow : (70 * halfWidth (7 / 2)) ^ (2 * 70) ≤ (4389 / 100 : ℝ) ^ (2 * 70) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hnum : (2 : ℝ) * (2 * (4389 / 100 : ℝ) ^ (2 * 70) / ((2 * 70).factorial : ℝ)) ≤ 1 / 10 ^ 10 := by
    norm_num [Nat.factorial]
  calc Real.sqrt (2 * halfWidth (7 / 2)) * (2 * (70 * halfWidth (7 / 2)) ^ (2 * 70) / ((2 * 70).factorial : ℝ))
      ≤ 2 * (2 * (4389 / 100 : ℝ) ^ (2 * 70) / ((2 * 70).factorial : ℝ)) := by gcongr
    _ ≤ 1 / 10 ^ 10 := hnum

theorem tailCos_nonneg : 0 ≤ tailCos (halfWidth (7 / 2)) 70 70 := by
  unfold tailCos; have := halfWidth_pos; positivity

theorem tailCosh_le : tailCosh (halfWidth (7 / 2)) 70 ≤ 1 / 10 ^ 100 := by
  unfold tailCosh
  have ha := halfWidth_pos
  have hb := halfWidth_le
  have hs := sqrt_two_a_le
  have hpow : (halfWidth (7 / 2) / 2) ^ (2 * 70) ≤ (1 / 2 : ℝ) ^ (2 * 70) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hnum : (2 : ℝ) * (2 * (1 / 2 : ℝ) ^ (2 * 70) / ((2 * 70).factorial : ℝ)) ≤ 1 / 10 ^ 100 := by
    norm_num [Nat.factorial]
  calc Real.sqrt (2 * halfWidth (7 / 2)) * (2 * (halfWidth (7 / 2) / 2) ^ (2 * 70) / ((2 * 70).factorial : ℝ))
      ≤ 2 * (2 * (1 / 2 : ℝ) ^ (2 * 70) / ((2 * 70).factorial : ℝ)) := by gcongr
    _ ≤ 1 / 10 ^ 100 := hnum

theorem tailCosh_nonneg : 0 ≤ tailCosh (halfWidth (7 / 2)) 70 := by
  unfold tailCosh; have := halfWidth_pos; positivity

theorem coshBound_le : coshBound (halfWidth (7 / 2)) ≤ 4 := by
  unfold coshBound
  have hs := sqrt_two_a_le
  have ha := halfWidth_pos
  have hb := halfWidth_le
  have hc : Real.cosh (halfWidth (7 / 2) / 2) ≤ 2 := by
    have h1 : Real.cosh (halfWidth (7 / 2) / 2) ≤ Real.cosh 1 := by
      rw [Real.cosh_le_cosh, abs_of_pos (by positivity), abs_one]; linarith
    have h2 : Real.cosh 1 ≤ 2 := by
      rw [Real.cosh_eq]
      have he := Real.exp_one_lt_d9
      have hi : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      linarith
    linarith
  calc Real.sqrt (2 * halfWidth (7 / 2)) * Real.cosh (halfWidth (7 / 2) / 2) ≤ 2 * 2 := by
        gcongr
    _ = 4 := by norm_num

/-! ## The five scalar hypotheses at `x = 7/2`, `T = 70`, `J = 70`, `λ = 8·10⁻¹¹` -/

theorem hJ_seventy :
    ((70 : ℝ) * halfWidth (7 / 2)) ^ 2 ≤ ((2 * ((70 : ℕ) : ℝ) + 1) * (2 * ((70 : ℕ) : ℝ) + 2) : ℝ) / 2 := by
  have ha := halfWidth_pos
  have hb := halfWidth_le
  have : ((70 : ℝ) * halfWidth (7 / 2)) ^ 2 ≤ (4389 / 100) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  norm_num at this ⊢; linarith

theorem hJh_seventy :
    (halfWidth (7 / 2) / 2) ^ 2 ≤ ((2 * ((70 : ℕ) : ℝ) + 1) * (2 * ((70 : ℕ) : ℝ) + 2) : ℝ) / 2 := by
  have ha := halfWidth_pos
  have hb := halfWidth_le
  have : (halfWidth (7 / 2) / 2) ^ 2 ≤ 1 := by
    rw [sq]; nlinarith
  norm_num; linarith

theorem tailLoss_le : tailLoss (halfWidth (7 / 2)) (7 / 2) 70 70 ≤ 1 / 10 ^ 17 := by
  unfold tailLoss
  have hc := tailCos_le
  have hc0 := tailCos_nonneg
  have hm := mbar_le
  have hm0 := mbar_nonneg
  have hpi := Real.pi_gt_three
  calc 70 * tailCos (halfWidth (7 / 2)) 70 70 ^ 2 * mbar (7 / 2) 70 / Real.pi
      ≤ 70 * (1 / 10 ^ 10) ^ 2 * 9 / 3 := by gcongr
    _ ≤ 1 / 10 ^ 17 := by norm_num

theorem hδ_seventy :
    tailLoss (halfWidth (7 / 2)) (7 / 2) 70 70 ≤ RiemannHypothesis.StabilityBand.farFloor (7 / 2) 70 := by
  linarith [tailLoss_le, farFloor_ge, (by norm_num : (1 : ℝ) / 10 ^ 17 ≤ 338 / 10000)]

theorem crossConst_le : crossConst (halfWidth (7 / 2)) (7 / 2) 70 70 ≤ 1 / 10 ^ 7 := by
  unfold crossConst
  have hb := coshBound_le
  have hb0 : 0 ≤ coshBound (halfWidth (7 / 2)) := by unfold coshBound; have := halfWidth_pos; positivity
  have hh := tailCosh_le
  have hh0 := tailCosh_nonneg
  have hc := tailCos_le
  have hc0 := tailCos_nonneg
  have hs := sqrt_two_a_le
  have hm := mbar_le
  have hm0 := mbar_nonneg
  have hpi := Real.pi_gt_three
  calc 2 * coshBound (halfWidth (7 / 2)) * tailCosh (halfWidth (7 / 2)) 70
        + 70 * Real.sqrt (2 * halfWidth (7 / 2)) * tailCos (halfWidth (7 / 2)) 70 70 * mbar (7 / 2) 70 / Real.pi
      ≤ 2 * 4 * (1 / 10 ^ 100) + 70 * 2 * (1 / 10 ^ 10) * 9 / 3 := by
        apply add_le_add
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) hh hh0 (by norm_num)
        · have hn : 0 ≤ 70 * Real.sqrt (2 * halfWidth (7 / 2)) * tailCos (halfWidth (7 / 2)) 70 70 * mbar (7 / 2) 70 :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hc0) hm0
          calc 70 * Real.sqrt (2 * halfWidth (7 / 2)) * tailCos (halfWidth (7 / 2)) 70 70 * mbar (7 / 2) 70 / Real.pi
              ≤ 70 * Real.sqrt (2 * halfWidth (7 / 2)) * tailCos (halfWidth (7 / 2)) 70 70 * mbar (7 / 2) 70 / 3 :=
                div_le_div_of_nonneg_left hn (by norm_num) hpi.le
            _ ≤ 70 * 2 * (1 / 10 ^ 10) * 9 / 3 := by
                apply div_le_div_of_nonneg_right _ (by norm_num)
                exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hc hc0 (by norm_num))
                  hm hm0 (by norm_num)
    _ ≤ 1 / 10 ^ 7 := by norm_num

theorem crossConst_nonneg : 0 ≤ crossConst (halfWidth (7 / 2)) (7 / 2) 70 70 := by
  unfold crossConst
  have hb0 : 0 ≤ coshBound (halfWidth (7 / 2)) := by unfold coshBound; have := halfWidth_pos; positivity
  have h1 := tailCosh_nonneg
  have h2 := tailCos_nonneg
  have h3 := mbar_nonneg
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb0) h1)
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) h2) h3) Real.pi_pos.le)

theorem hS_seventy :
    crossConst (halfWidth (7 / 2)) (7 / 2) 70 70 ^ 2 ≤
      (8 / 10 ^ 11) * (RiemannHypothesis.StabilityBand.farFloor (7 / 2) 70 - tailLoss (halfWidth (7 / 2)) (7 / 2) 70 70) := by
  have hC := crossConst_le
  have hC0 := crossConst_nonneg
  have hf := farFloor_ge
  have ht := tailLoss_le
  have h1 : crossConst (halfWidth (7 / 2)) (7 / 2) 70 70 ^ 2 ≤ (1 / 10 ^ 7) ^ 2 := pow_le_pow_left₀ hC0 hC 2
  have h2 : (1 / 10 ^ 7 : ℝ) ^ 2 ≤ (8 / 10 ^ 11) * (338 / 10000 - 1 / 10 ^ 17) := by norm_num
  have h3 : (8 / 10 ^ 11 : ℝ) * (338 / 10000 - 1 / 10 ^ 17) ≤
      (8 / 10 ^ 11) * (RiemannHypothesis.StabilityBand.farFloor (7 / 2) 70 - tailLoss (halfWidth (7 / 2)) (7 / 2) 70 70) := by
    gcongr
  linarith

/-! ## Level 3 from the block alone -/

/-- **`PFLevel 3` from the `70 × 70` block**: with the five scalar hypotheses checked above, the DAG's photon-free positivity at
level 3 follows from the one block inequality `8·10⁻¹¹ ‖p‖² ≤ Q(p)` on the even polynomials of degree `< 140` on `[−a, a]`,
`a = log(7/2)/2`. -/
theorem pfLevel_three_of_block
    (hK : ∀ p ∈ polySpace (halfWidth (7 / 2)) 70,
      (8 / 10 ^ 11 : ℝ) * ‖p‖ ^ 2 ≤ quadForm (7 / 2) 70 (halfWidth (7 / 2)) p) :
    RH.Thesis.Transfer.PFLevel 3 := by
  intro g hg _
  have hg' : RiemannHypothesis.IsWindow 3 g := ⟨hg.smooth, hg.even, hg.support⟩
  exact stability_band_of_finite (x := 7 / 2) (T := 70) (by norm_num) (by norm_num) 70 (by norm_num)
    hJ_seventy hJh_seventy hK hδ_seventy hS_seventy 3 (by norm_num) (by norm_num) g hg'

end RH.LevelThree.Band
