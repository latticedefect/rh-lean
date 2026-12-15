-- MOVED from intake/raw/plans_2026-11-16/modular_bootstrap/TemperatureLink.lean@b75b7a677 (whole file, raw).
import Mathlib
import Theorems.Thm_RH_Theta_ThetaAux_mellin_theta_eq
import Theorems.Thm_RH_Theta_ThetaAux_mellin_theta_split
import Theorems.Thm_RH_CMWindow_Level_norm_coeff_le
import Theorems.Thm_RH_CMStrip_completed_swap
import Theorems.Thm_RH_CMStrip_completed_dual_eq_LSeries

/-!
The link to the temperature, applied to the theta function of a level.

hexagon:2611.00174v1, appendix A: a crossing relation in the temperature is a reflection of the Mellin transform.
A level of the record carries such a relation, its Fricke identity `θ_S(1/y) = -y² θ_D(y)`: weight 2, sign -1, between
the level's theta function and its dual. This file reads the record's completed function, its swap and its dual
formula as that reflection.

Run: `lake env lean intake/raw/plans_2026-11-16/modular_bootstrap/TemperatureLink.lean`.
-/

open Complex MeasureTheory Set
open scoped Real

namespace RH.Bootstrap.TemperatureLink

open RH.Theta RH.CMStrip RH.CMWindow

/-- A crossing relation of weight `k` and sign `ε` between two functions of the temperature,
`F β = ε β^{-k} G(1/β)`, is the reflection `s ↦ k - s` between their Mellin transforms. No convergence is assumed:
it is one change of variables. -/
theorem mellin_reflect_of_crossing_pair (F G : ℝ → ℂ) (k ε : ℂ)
    (h : ∀ β : ℝ, 0 < β → F β = ε * ((β : ℂ) ^ (-k) * G β⁻¹)) (s : ℂ) :
    mellin F s = ε * mellin G (k - s) := by
  have h1 : mellin F s = mellin (fun t : ℝ => ε • ((t : ℂ) ^ (-k) • G t⁻¹)) s := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    simp only [smul_eq_mul]
    rw [h t ht']
  have h3 : -(s + -k) = k - s := by ring
  rw [h1, mellin_const_smul, mellin_cpow_smul, mellin_comp_inv, h3, smul_eq_mul]

variable {T : StripTarget}

/-- The Fricke identity of a level is a crossing relation in the temperature, of weight 2 and sign `-1`, between the
level's theta function and the theta function of its dual coefficients. -/
theorem stripLevel_crossing (L : StripLevel T) (β : ℝ) (hβ : 0 < β) :
    theta L.coeff L.q β = (-1 : ℂ) * ((β : ℂ) ^ (-(2 : ℂ)) * theta L.D L.q β⁻¹) := by
  have h := L.fricke β⁻¹ (inv_pos.mpr hβ)
  rw [one_div, inv_inv] at h
  have e : (β : ℂ) ^ (-(2 : ℂ)) = ((β⁻¹ : ℝ) : ℂ) ^ 2 := by
    rw [cpow_neg, Complex.cpow_two, Complex.ofReal_inv, inv_pow]
  rw [h, e]
  ring

/-- The Fricke identity read from the dual side: the dual theta function at `1/y` is `-y²` times the level's. -/
theorem stripLevel_fricke_dual (L : StripLevel T) (y : ℝ) (hy : 0 < y) :
    theta L.D L.q (1 / y) = -((y : ℂ) ^ 2) * theta L.coeff L.q y := by
  have h := L.fricke y⁻¹ (inv_pos.mpr hy)
  rw [one_div, inv_inv] at h
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have e : -((y : ℂ) ^ 2) * (-((y : ℂ)⁻¹ ^ 2) * theta L.D L.q y⁻¹) = theta L.D L.q y⁻¹ := by
    have h1 : (y : ℂ) ^ 2 * (y : ℂ)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hy', one_pow]
    linear_combination (theta L.D L.q y⁻¹) * h1
  rw [one_div, h, Complex.ofReal_inv, e]

/-- The reflection of a level: the Mellin transform of its theta function at `s` is minus that of the dual theta
function at `2 - s`, for every `s`. This is the paper's reflection at weight 2 and sign `-1`, from the Fricke
identity alone. -/
theorem stripLevel_mellin_reflect (L : StripLevel T) (s : ℂ) :
    mellin (theta L.coeff L.q) s = - mellin (theta L.D L.q) (2 - s) := by
  have h := mellin_reflect_of_crossing_pair (theta L.coeff L.q) (theta L.D L.q) 2 (-1)
    (fun β hβ => stripLevel_crossing L β hβ) s
  rw [h]
  ring

/-- The record's completed function of a level is the Mellin transform of its theta function in the temperature. -/
theorem completed_eq_mellin (L : StripLevel T) (s : ℂ) :
    completed L.coeff L.D L.q s = mellin (theta L.coeff L.q) s :=
  ((Theta.ThetaAux.mellin_theta_split L.q_pos L.norm_coeff_le L.dual_bound L.fricke s).2).symm

/-- The swap of the completed function, `completed S D q s = -completed D S q (2 - s)`, is the reflection of the
level: both sides are Mellin transforms in the temperature, and the Fricke identity exchanges them. -/
theorem completed_swap_via_temperature (L : StripLevel T) (s : ℂ) :
    completed L.coeff L.D L.q s = -completed L.D L.coeff L.q (2 - s) := by
  have hD := (Theta.ThetaAux.mellin_theta_split L.q_pos L.dual_bound L.norm_coeff_le
    (fun y hy => stripLevel_fricke_dual L y hy) (2 - s)).2
  rw [completed_eq_mellin, stripLevel_mellin_reflect, hD]

/-- The dual formula of a level through the link to the temperature. Left of `Re s = -1/2` the completed function
is minus `Γ(2 - s)` times the dual L-series at `2 - s`, scaled by the level: the reflection carries `s` to `2 - s`,
where the theta function of the dual is a convergent sum of exponentials and its Mellin transform is `Γ` times its
Dirichlet series. -/
theorem completed_dual_via_temperature (L : StripLevel T) {s : ℂ} (hs : s.re < -1 / 2) :
    completed L.coeff L.D L.q s =
      -(Complex.Gamma (2 - s) * (((2 * π / Real.sqrt L.q : ℝ) : ℂ)) ^ (-(2 - s)) * LSeries L.D (2 - s)) := by
  have hs2 : 5 / 2 < (2 - s).re := by simp; linarith
  rw [completed_eq_mellin, stripLevel_mellin_reflect,
    Theta.ThetaAux.mellin_theta_eq L.dual_bound L.q_pos hs2]

end RH.Bootstrap.TemperatureLink

#print axioms RH.Bootstrap.TemperatureLink.mellin_reflect_of_crossing_pair
#print axioms RH.Bootstrap.TemperatureLink.stripLevel_crossing
#print axioms RH.Bootstrap.TemperatureLink.stripLevel_fricke_dual
#print axioms RH.Bootstrap.TemperatureLink.stripLevel_mellin_reflect
#print axioms RH.Bootstrap.TemperatureLink.completed_eq_mellin
#print axioms RH.Bootstrap.TemperatureLink.completed_swap_via_temperature
#print axioms RH.Bootstrap.TemperatureLink.completed_dual_via_temperature
