import OAI.Bridge.Throat
import OAI.Bridge.PhotonLevel
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The archimedean place on the levels: the throat's dilation flow and the `Γ`-factor (2026-10-22)

`Throat` built the archimedean state `ξ` and the dilation flow `U_x f(u) = e^{x/2} f(e^x u)` (unitary, Lemma A's
`1/√cosh`). Every photon level divides by `X^s Γ(s)` (`PhotonLevel.F = M/(6 X^s Γ(s))`, `X = scale q`). This file joins
the two, with exact identities:

* `mellin_dilate` (**proved**): the dilation flow is diagonal on the Mellin side, `M(U_x f)(s) = e^{x(½ − s)}·M f(s)`.
* `norm_dilate_factor`, `norm_dilate_factor_half`, `norm_dilate_factor_ne_one` (**proved**):
  `|e^{x(½ − s)}| = e^{x(½ − Re s)}`. It is `1` for every `x` exactly when `Re s = ½`. The critical line is where the
  dilation flow acts unitarily on Mellin modes.
* `mellin_heat` (**proved**): the heat state at scale `X`, `e^{−t/X}`, has Mellin transform `X^s Γ(s)` (`Re s > 0`).
* `heat_eq_dilate` (**proved**): `e^{−t/X} = √X · (U_{−log X} e^{−·})(t)`. The scale-`X` heat state is the dilated
  heat state.
* `level_F_eq_mellin` (**proved**): every photon level is `F = M / (6 · M[e^{−t/X}])`. Its archimedean factor is the Mellin
  transform of the dilated heat state.
* `mellin_heat_via_dilate` (**proved**): the same factor through the flow,
  `M[e^{−t/X}](s) = √X · e^{−log X (½ − s)} · Γ(s)`.

Not done here: the signal as a dilation coefficient (the archimedean state paired with a vector built from the completed
`1/Λ`), and the spectral side of the throat (`1/√cosh` as the Fourier transform of `|Γ(¼ + it/2)|²`, Mellin–Plancherel).
-/

namespace OAI

noncomputable section
open Complex MeasureTheory

namespace Bridge.Archimedean
open Bridge.Throat Bridge.PhotonLevels Bridge.CMStrip

theorem exp_cpow (x : ℝ) (s : ℂ) : ((Real.exp x : ℝ) : ℂ) ^ s = Complex.exp (x * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]

/-- **The dilation flow is diagonal on the Mellin side.** -/
theorem mellin_dilate (x : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    mellin (fun u => (dilate x f u : ℂ)) s =
      Complex.exp (x * (1 / 2 - s)) * mellin (fun u => (f u : ℂ)) s := by
  have h : (fun u => (dilate x f u : ℂ)) =
      fun u => ((Real.exp (x / 2) : ℝ) : ℂ) • (fun t => (f t : ℂ)) (Real.exp x * u) := by
    funext u; simp [dilate, smul_eq_mul]
  rw [h, mellin_const_smul (fun u => (fun t => (f t : ℂ)) (Real.exp x * u)) s,
    mellin_comp_mul_left (fun t => (f t : ℂ)) s (Real.exp_pos x)]
  simp only [smul_eq_mul]
  rw [exp_cpow, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem norm_dilate_factor (x : ℝ) (s : ℂ) :
    ‖Complex.exp (x * (1 / 2 - s))‖ = Real.exp (x * (1 / 2 - s.re)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

/-- On the critical line the dilation flow is unimodular on Mellin modes, at every time. -/
theorem norm_dilate_factor_half (x : ℝ) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖Complex.exp (x * (1 / 2 - s))‖ = 1 := by
  rw [norm_dilate_factor, hs, sub_self, mul_zero, Real.exp_zero]

/-- Off the critical line it is not, at any nonzero time. -/
theorem norm_dilate_factor_ne_one {x : ℝ} (hx : x ≠ 0) {s : ℂ} (hs : s.re ≠ 1 / 2) :
    ‖Complex.exp (x * (1 / 2 - s))‖ ≠ 1 := by
  rw [norm_dilate_factor]
  intro h
  have h0 : x * (1 / 2 - s.re) = 0 := by
    have := Real.exp_eq_one_iff (x * (1 / 2 - s.re)) |>.mp h
    exact this
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact hx h1
  · exact hs (by linarith)

/-- **The heat state at scale `X` has Mellin transform `X^s Γ(s)`.** -/
theorem mellin_heat {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t => ((Real.exp (-t / X) : ℝ) : ℂ)) s = (X : ℂ) ^ s * Complex.Gamma s := by
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs (inv_pos.mpr hX)
  unfold mellin
  have e : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • ((Real.exp (-t / X) : ℝ) : ℂ) =
      (t : ℂ) ^ (s - 1) * Complex.exp (-((X⁻¹ : ℝ) * (t : ℂ))) := fun t => by
    rw [smul_eq_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  simp_rw [e]
  rw [h]
  congr 1
  push_cast
  rw [one_div, inv_inv]

/-- The scale-`X` heat state is the dilated heat state: `e^{−t/X} = √X · (U_{−log X} e^{−·})(t)`. -/
theorem heat_eq_dilate {X : ℝ} (hX : 0 < X) (t : ℝ) :
    Real.exp (-t / X) = Real.sqrt X * dilate (-Real.log X) (fun u => Real.exp (-u)) t := by
  unfold dilate
  have h1 : Real.exp (-Real.log X / 2) = (Real.sqrt X)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX, ← Real.exp_neg]
    congr 1; ring
  have h2 : Real.exp (-Real.log X) = X⁻¹ := by rw [Real.exp_neg, Real.exp_log hX]
  rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hX).ne', one_mul]
  congr 1
  field_simp

/-- **The level's archimedean factor through the flow:** `M[e^{−t/X}](s) = √X · e^{−log X (½ − s)} · Γ(s)`. -/
theorem mellin_heat_via_dilate {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t => ((Real.exp (-t / X) : ℝ) : ℂ)) s =
      (Real.sqrt X : ℂ) * (Complex.exp (-Real.log X * (1 / 2 - s)) * Complex.Gamma s) := by
  have e : (fun t => ((Real.exp (-t / X) : ℝ) : ℂ)) =
      fun t => ((Real.sqrt X : ℝ) : ℂ) • (fun u => (dilate (-Real.log X) (fun v => Real.exp (-v)) u : ℂ)) t := by
    funext t; rw [heat_eq_dilate hX t]; simp [smul_eq_mul]
  have hm : mellin (fun u => ((Real.exp (-u) : ℝ) : ℂ)) s = Complex.Gamma s := by
    have := mellin_heat one_pos hs
    simpa only [div_one, Complex.ofReal_one, Complex.one_cpow, one_mul] using this
  rw [e, mellin_const_smul, mellin_dilate, smul_eq_mul, hm, Complex.ofReal_neg]

/-- **Every photon level divides by the Mellin transform of the dilated heat state.** -/
theorem level_F_eq_mellin {T : PhotonTarget} (P : PhotonLevel T) {s : ℂ} (hs : 0 < s.re) :
    P.F s = P.M s / (6 * mellin (fun t => ((Real.exp (-t / scale P.q) : ℝ) : ℂ)) s) := by
  rw [mellin_heat (scale_pos P.q_pos) hs]
  rfl

end Bridge.Archimedean

end

end OAI

#print axioms OAI.Bridge.Archimedean.mellin_dilate
#print axioms OAI.Bridge.Archimedean.norm_dilate_factor_ne_one
#print axioms OAI.Bridge.Archimedean.mellin_heat_via_dilate
#print axioms OAI.Bridge.Archimedean.level_F_eq_mellin
