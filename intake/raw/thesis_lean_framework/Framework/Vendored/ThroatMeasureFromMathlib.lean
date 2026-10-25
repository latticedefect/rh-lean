/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The throat measure from Mathlib's `Gammaℝ`

§8.11 of `proof.md` (receipt 071b) identifies the MP5 throat measure with
`|Γ(1/4 + it/2)|²`. Mathlib's archimedean Euler factor `Complex.Gammaℝ s`
is defined as `π^(-s/2) * Γ(s/2)`. At the critical-line argument
`s = 1/2 + I·t` we have `s/2 = 1/4 + I·t/2` — the **same** Γ-evaluation
point as the framework's `throatMeasure`. So:

`Gammaℝ (1/2 + I·t) = π^(-(1/2+I·t)/2) · Γ(1/4 + I·t/2)`

Taking modulus-squared, the cpow prefactor contributes
`|π^(-(1/2+I·t)/2)|² = π^(2 · Re(-(1/2+I·t)/2)) = π^(-1/2)`
(real positive π, so `‖π^z‖ = π^(re z)`).

This file proves the bridge identity:

`‖Gammaℝ (1/2 + I·t)‖² = π^(-1/2) · ‖Γ(1/4 + I·t/2)‖²`

The real scalar `π^(-1/2) = 1/√π` is positive. This is the missing
algebraic link between Mathlib's completed-zeta archimedean factor and
RHProof.ThroatMeasure.throatMeasure (and via `completedRiemannZeta_eq`,
into the functional equation kernel).
-/

namespace Framework.Vendored.ThroatMeasureFromMathlib

open Complex Real

/-- The framework's Γ-argument at the critical-line height `t`. -/
noncomputable def gammaArg (t : ℝ) : ℂ :=
  Complex.Gamma ((1 : ℂ) / 4 + Complex.I * (t : ℂ) / 2)

/-- The framework's throat measure (receipt 071b). -/
noncomputable def throatMeasure (t : ℝ) : ℝ := ‖gammaArg t‖ ^ 2

/-- Algebraic simplification: at `s = 1/2 + I·t`, `s/2 = 1/4 + I·t/2`. -/
lemma half_critical_eq (t : ℝ) :
    ((1 : ℂ) / 2 + Complex.I * (t : ℂ)) / 2 =
      (1 : ℂ) / 4 + Complex.I * (t : ℂ) / 2 := by
  ring

/-- The Gamma part of `Gammaℝ (1/2 + I·t)` is exactly the framework's
`gammaArg t`. -/
lemma Gamma_half_critical_eq_gammaArg (t : ℝ) :
    Complex.Gamma (((1 : ℂ) / 2 + Complex.I * (t : ℂ)) / 2) = gammaArg t := by
  rw [half_critical_eq]
  rfl

/-- Real part of `-(1/2 + I·t)/2` is `-1/4`. -/
lemma re_neg_half_critical_div_two (t : ℝ) :
    (-((1 : ℂ) / 2 + Complex.I * (t : ℂ)) / 2).re = -(1 / 4) := by
  simp [Complex.neg_re, Complex.add_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Norm of the cpow prefactor `π^(-(1/2+I·t)/2)` equals `π^(-1/4)`. -/
lemma norm_pi_cpow_factor (t : ℝ) :
    ‖((Real.pi : ℂ)) ^ (-((1 : ℂ) / 2 + Complex.I * (t : ℂ)) / 2)‖ =
      Real.pi ^ (-(1 / 4 : ℝ)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  congr 1
  exact re_neg_half_critical_div_two t

/-- **The bridge identity.** Mathlib's archimedean Gamma factor at the
critical line `s = 1/2 + I·t` has modulus-squared equal to a positive real
scalar `π^(-1/2)` times the framework's throat measure.

This is the algebraic content of §8.11 that links `completedRiemannZeta`
to RHProof.ThroatMeasure: the modulus of the cpow prefactor is the only
"extra" piece on top of the framework's Γ-modulus, and it is a positive
constant that contributes nothing to positivity arguments. -/
theorem norm_sq_Gammaℝ_critical (t : ℝ) :
    ‖Complex.Gammaℝ ((1 : ℂ) / 2 + Complex.I * (t : ℂ))‖ ^ 2 =
      Real.pi ^ (-(1 / 2 : ℝ)) * throatMeasure t := by
  unfold throatMeasure
  rw [Complex.Gammaℝ_def, norm_mul, mul_pow]
  rw [Gamma_half_critical_eq_gammaArg]
  congr 1
  -- prefactor: ‖π^(-(1/2+It)/2)‖² = π^(-1/4) * π^(-1/4) = π^(-1/2)
  rw [norm_pi_cpow_factor]
  rw [← Real.rpow_mul_natCast Real.pi_pos.le (-(1/4 : ℝ)) 2]
  congr 1
  norm_num

/-- Positivity of the scalar `π^(-1/2)`. -/
lemma pi_rpow_neg_half_pos : 0 < Real.pi ^ (-(1 / 2 : ℝ)) :=
  Real.rpow_pos_of_pos Real.pi_pos _

/-- The scalar is exactly `1/√π`. -/
lemma pi_rpow_neg_half_eq_inv_sqrt :
    Real.pi ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt Real.pi := by
  rw [Real.rpow_neg Real.pi_pos.le, Real.sqrt_eq_rpow]
  simp [one_div]

/-- **Corollary**: identifying the scalar explicitly as `1/√π`. -/
theorem norm_sq_Gammaℝ_critical_inv_sqrt (t : ℝ) :
    ‖Complex.Gammaℝ ((1 : ℂ) / 2 + Complex.I * (t : ℂ))‖ ^ 2 =
      (1 / Real.sqrt Real.pi) * throatMeasure t := by
  rw [norm_sq_Gammaℝ_critical, pi_rpow_neg_half_eq_inv_sqrt]

/-! ## Connection to `completedRiemannZeta`

Mathlib defines `completedRiemannZeta s = Gammaℝ s · riemannZeta s`
(modulo the subtractions absorbed into `completedRiemannZeta₀` per
`completedRiemannZeta_eq`). On the critical line `s = 1/2 + I·t`,
the modulus factors as

  `‖completedRiemannZeta (1/2 + I·t)‖² =
       (1/√π) · throatMeasure t · ‖riemannZeta (1/2 + I·t)‖²`

so positivity of the throat measure (which is `‖·‖²`, hence trivially
nonneg) combined with positivity of `1/√π` reduces zero detection of
`completedRiemannZeta` on the critical line to zero detection of
`riemannZeta` itself — the standard reduction.

Receipt 071b shows the throat measure is **exactly** the CCM 2024
archimedean measure `dm` (Theorem 3.1, the throat dilation Gaussian
autocorrelation), to 26 digits. This file provides the Mathlib-side
hookup: the same Γ-factor lives inside `Gammaℝ`. -/

end Framework.Vendored.ThroatMeasureFromMathlib
