-- VENDORED from intake/raw/plans_2026-11-08/flip_temperature/FlipTemperature.lean@9deb741f (whole file, sealed as it is; source sha256 00c782d71bdf97656b342d6fa49ade8b33a981d46d31b46494253c158467dfc1): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_DoorsMisc_Counting
import Theorems.Thm_RH_Counting_A_two_half_flips
import Theorems.Thm_RH_Counting_B_archKernel_eq_two_thetaDeriv
import Theorems.Thm_RH_Counting_B_weilForm_floor_sub_flips
import Theorems.Thm_RH_Stitch_B2_primeComb_eq_zero_of_le_two

/-!
# FlipTemperature: the flip rate is the temperature

Tom: "the flip is temperature", "there is no energy at planck scale extremal blackholes", "Yes, in scratch".

The flip of `RH.Counting` (the full imaginary shift, `cosh(z + iπ) = −cosh z`) is one trip around the thermal circle
`β = 2π/κ`, so the flip rate `1/β` is the temperature `κ/(2π)` (`flip_pow`, `flipRate_eq_temp`, `counting_flip_period`). For fold rung
`D` the inner temperature is `(D − 2)/(2πD)`, `D − 1` times the outer one, and it goes to `0` at the extremal limit `D → 2`
(`rung_temps`, `rung_temp_tendsto_extremal`). At the level-2 base the prime half-flip term of the sealed `rh_iff_floor_ge_flips` is
`0` and the Weil form is the thermal floor alone (`flipTerm_eq_zero_base`). The sealed throat `(cosh(t/2))^(−1/2)` (`h = ¼`) decays
like `e^{−t/4}`, the rate `RH.Paths.Scattering.LaxPhillips.rh_iff_LP_decay` asks of every eigenmode (`throat_rate`).

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-08/flip_temperature/FlipTemperature.lean`.
Checked with `lake env lean` at the pin: every theorem below depends on at most `[propext, Classical.choice, Quot.sound]`.
-/

open Complex

namespace RH.FlipTemperature

/-- The thermal circle of surface gravity `κ`: `β = 2π/κ`. -/
noncomputable def beta (κ : ℝ) : ℝ := 2 * Real.pi / κ

/-- The temperature `κ/(2π)`. -/
noncomputable def temp (κ : ℝ) : ℝ := κ / (2 * Real.pi)

/-- **One flip per thermal period**: the half-weight phase `e^{iκτ/2}` is `(−1)^n` after `n` periods `β = 2π/κ`. -/
theorem flip_pow {κ : ℝ} (hκ : κ ≠ 0) (n : ℕ) :
    Complex.exp (I * ((κ / 2 : ℝ) : ℂ) * ((n * beta κ : ℝ) : ℂ)) = (-1) ^ n := by
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  have e : I * ((κ / 2 : ℝ) : ℂ) * ((n * beta κ : ℝ) : ℂ) = n * (Real.pi * I) := by
    unfold beta; push_cast; field_simp
  rw [e, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- **The flip rate is the temperature**: one flip per period `β`, so flips per unit time `1/β = κ/(2π)`. -/
theorem flipRate_eq_temp (κ : ℝ) : 1 / beta κ = temp κ := by
  unfold beta temp; rw [one_div_div]

/-- **The Counting file's flip is one thermal period**: in the scaling variable `x = πt/β`, shifting `t` by `iβ` is the shift
`x ↦ x + iπ`, two KMS half periods, and `cosh` changes sign (the sealed `RH.Counting.A.two_half_flips`). -/
theorem counting_flip_period {β : ℝ} (hβ : β ≠ 0) (t : ℂ) :
    Complex.cosh ((Real.pi : ℂ) * (t + I * β) / β) = - Complex.cosh ((Real.pi : ℂ) * t / β) := by
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  rw [show (Real.pi : ℂ) * (t + I * β) / β
      = ((Real.pi : ℂ) * t / β + (Real.pi : ℂ) / 2 * I) + (Real.pi : ℂ) / 2 * I by field_simp; ring]
  exact RH.Counting.A.two_half_flips _

/-- **The rung's temperatures**: with `κ₋ = (D − 2)/D` and `κ₊ = (D − 2)/(D(D − 1))` (fold rung `D > 2`), `T₋ = (D − 2)/(2πD)` and
`T₋ = (D − 1) T₊`. -/
theorem rung_temps {D : ℝ} (hD : 2 < D) :
    temp ((D - 2) / D) = (D - 2) / (2 * Real.pi * D) ∧
      temp ((D - 2) / D) = (D - 1) * temp ((D - 2) / (D * (D - 1))) := by
  have hD0 : D ≠ 0 := by linarith
  have hD1 : D - 1 ≠ 0 := by linarith
  unfold temp
  constructor
  · field_simp
  · field_simp

/-- **Extremal is zero temperature**: as `D → 2⁺` (the horizons merge, `a → M`), `T₋ = temp ((D − 2)/D) → 0`: no flips. -/
theorem rung_temp_tendsto_extremal :
    Filter.Tendsto (fun D : ℝ => temp ((D - 2) / D)) (nhdsWithin 2 (Set.Ioi 2)) (nhds 0) := by
  have hc : ContinuousAt (fun D : ℝ => temp ((D - 2) / D)) 2 := by
    unfold temp
    exact ((continuousAt_id.sub continuousAt_const).div continuousAt_id (by norm_num)).div_const _
  have h0 : temp ((2 - 2) / 2) = 0 := by unfold temp; norm_num
  rw [← h0]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

open RH.Thesis in
/-- **No flips at the bedrock**: on a level-`x` window with `1 < x ≤ 2` and zero pole moment, the prime half-flip term is `0` and the
Weil form is the thermal floor alone. -/
theorem flipTerm_eq_zero_base {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 2) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hpole : poleMoment g = 0) :
    RH.Counting.B.flipTerm x g = 0 ∧ weilForm x g = RH.Counting.B.floorTerm g := by
  have hsub := RH.Counting.B.weilForm_floor_sub_flips hg hpole
  have hW : weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
    unfold weilForm; rw [hpole, RH.Stitch.B2.primeComb_eq_zero_of_le_two hx hx2 g hg]; ring
  have hF : RH.Counting.B.floorTerm g
      = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
    unfold RH.Counting.B.floorTerm
    have h : ∀ τ : ℝ, cosTransform g τ ^ 2 * deriv RH.Counting.B.theta τ
        = (1 / 2) * (cosTransform g τ ^ 2 * archKernel τ) := by
      intro τ; rw [RH.Counting.B.archKernel_eq_two_thetaDeriv]; ring
    simp_rw [h]; rw [MeasureTheory.integral_const_mul]; ring
  constructor <;> linarith

/-- **The throat decays at exactly the RH rate**: the sealed throat correlator `thermal (1/4) x = (cosh x)^(−1/2)` (weight `h = ¼`),
in the time `t = 2x` of the circle `β = 2π`, lies between `e^{−t/4}` and `√2 e^{−t/4}` for `t ≥ 0`. -/
theorem throat_rate {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t / 4) ≤ RH.Counting.A.thermal (1 / 4) (t / 2) ∧
      RH.Counting.A.thermal (1 / 4) (t / 2) ≤ Real.sqrt 2 * Real.exp (-t / 4) := by
  unfold RH.Counting.A.thermal
  have hexp : (-2 : ℝ) * (1 / 4) = -(1 / 2) := by norm_num
  rw [hexp]
  set y := t / 2 with hy
  have hc_pos : 0 < Real.cosh y := Real.cosh_pos y
  have hup : Real.cosh y ≤ Real.exp y := by
    rw [Real.cosh_eq]; have := Real.exp_le_exp.mpr (show -y ≤ y by rw [hy]; linarith); linarith
  have hlow : Real.exp y / 2 ≤ Real.cosh y := by
    rw [Real.cosh_eq]; have := Real.exp_pos (-y); linarith
  have e1 : Real.exp y ^ (-(1 / 2 : ℝ)) = Real.exp (-t / 4) := by
    rw [← Real.exp_mul]; congr 1; rw [hy]; ring
  have e2 : (Real.exp y / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 * Real.exp (-t / 4) := by
    rw [Real.div_rpow (Real.exp_pos y).le (by norm_num), e1, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      div_inv_eq_mul, mul_comm]
  constructor
  · rw [← e1]; exact Real.rpow_le_rpow_of_nonpos hc_pos hup (by norm_num)
  · rw [← e2]; exact Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num)

end RH.FlipTemperature
