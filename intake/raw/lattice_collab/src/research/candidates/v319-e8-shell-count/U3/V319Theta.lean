import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# V319 U3: the Jacobi thetas `θ₂, θ₃, θ₄` and their `S`/`T` laws

Unit U3 of route R1 (`θ_E8 = ½(θ₂⁸ + θ₃⁸ + θ₄⁸) = E₄`) toward the octavian shell count
`|shell n| = 240·σ₃(n)` (scope `research/candidates/v319-e8-shell-count/SCOPE.md`, §3, line 119).
This module owns the three theta definitions; later units import them.

## Definition choice (recorded)

All three are total functions `ℂ → ℂ` built from Mathlib's `jacobiTheta₂`
(`jacobiTheta₂ z τ = ∑' n : ℤ, cexp (2πi n z + πi n² τ)`):

* `theta3 τ = jacobiTheta₂ 0 τ`,
* `theta4 τ = jacobiTheta₂ (1/2) τ`,
* `theta2 τ = cexp (πiτ/4) · jacobiTheta₂ (τ/2) τ`.

On the upper half plane (`0 < τ.im`) they equal the displayed series
(`hasSum_theta3`, `hasSum_theta4`, `hasSum_theta2`):
`θ₃ = Σₙ exp(πi n² τ)`, `θ₄ = Σₙ (-1)ⁿ exp(πi n² τ)`, `θ₂ = Σₙ exp(πi (n+½)² τ)`, `n ∈ ℤ`.
Off the upper half plane the values are Mathlib's convention (`jacobiTheta₂_undef`: the
`tsum` of a non-summable family is `0`); no statement below uses them there except the
`T` laws, which hold for every `τ : ℂ` termwise.

## Laws proved

* `T`: `theta3 (τ+1) = theta4 τ`, `theta4 (τ+1) = theta3 τ` and
  `theta2 (τ+1) = cexp (πi/4) · theta2 τ`, hence `theta2 (τ+1)^8 = theta2 τ^8`, for all `τ : ℂ`.
* `S` (exact, principal branch, any `τ ≠ 0`):
  `theta3 (-1/τ) = (-Iτ)^(1/2) · theta3 τ`, `theta2 (-1/τ) = (-Iτ)^(1/2) · theta4 τ`,
  `theta4 (-1/τ) = (-Iτ)^(1/2) · theta2 τ`.
* `S`, eighth powers, for `0 < τ.im`: `θ₃(-1/τ)⁸ = τ⁴θ₃(τ)⁸`, `θ₂(-1/τ)⁸ = τ⁴θ₄(τ)⁸`,
  `θ₄(-1/τ)⁸ = τ⁴θ₂(τ)⁸`; the eighth power removes the branch: `((-Iτ)^(1/2))⁸ = (-Iτ)⁴ = τ⁴`.
* The same laws restated on `ℍ` through `ModularGroup.S • τ` and `ModularGroup.T • τ`.

No hypothesis beyond `τ ≠ 0` / `0 < τ.im` is used. Only Mathlib is imported.
-/

open Complex Real
open scoped UpperHalfPlane

namespace DesertOctavian.V319

noncomputable section

/-! ## Definitions -/

/-- `θ₃(τ) = Σ_{n∈ℤ} exp(πi n² τ)`, as `jacobiTheta₂ 0 τ`. -/
def theta3 (τ : ℂ) : ℂ := jacobiTheta₂ 0 τ

/-- `θ₄(τ) = Σ_{n∈ℤ} (-1)ⁿ exp(πi n² τ)`, as `jacobiTheta₂ (1/2) τ`. -/
def theta4 (τ : ℂ) : ℂ := jacobiTheta₂ (1 / 2) τ

/-- `θ₂(τ) = Σ_{n∈ℤ} exp(πi (n+½)² τ)`, as `exp(πiτ/4) · jacobiTheta₂ (τ/2) τ`. -/
def theta2 (τ : ℂ) : ℂ := cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ

/-! ## The displayed series on the upper half plane -/

/-- `(-1)ⁿ = exp(πi n)` for `n : ℤ`. -/
theorem neg_one_zpow_eq_exp (n : ℤ) : (-1 : ℂ) ^ n = cexp (π * I * n) := by
  rw [← exp_pi_mul_I, ← exp_int_mul]
  congr 1
  ring

/-- `θ₃(τ) = Σ_{n∈ℤ} exp(πi n² τ)` for `0 < τ.im`. -/
theorem hasSum_theta3 {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ => cexp (π * I * (n : ℂ) ^ 2 * τ)) (theta3 τ) := by
  have h := hasSum_jacobiTheta₂_term 0 hτ
  simp only [jacobiTheta₂_term, mul_zero, zero_add] at h
  exact h

/-- `θ₄(τ) = Σ_{n∈ℤ} (-1)ⁿ exp(πi n² τ)` for `0 < τ.im`. -/
theorem hasSum_theta4 {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ => (-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * τ)) (theta4 τ) := by
  have h := hasSum_jacobiTheta₂_term (1 / 2) hτ
  have e : (fun n : ℤ => jacobiTheta₂_term n (1 / 2) τ) =
      fun n : ℤ => (-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * τ) := by
    funext n
    rw [jacobiTheta₂_term, Complex.exp_add, neg_one_zpow_eq_exp]
    congr 2
    ring
  rw [e] at h
  exact h

/-- `θ₂(τ) = Σ_{n∈ℤ} exp(πi (n+½)² τ)` for `0 < τ.im`. -/
theorem hasSum_theta2 {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ => cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)) (theta2 τ) := by
  have h := (hasSum_jacobiTheta₂_term (τ / 2) hτ).mul_left (cexp (π * I * τ / 4))
  have e : (fun n : ℤ => cexp (π * I * τ / 4) * jacobiTheta₂_term n (τ / 2) τ) =
      fun n : ℤ => cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) := by
    funext n
    rw [jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    ring
  rw [e] at h
  exact h

/-- The series form as a `tsum`: `θ₃(τ) = ∑' n : ℤ, exp(πi n² τ)` for `0 < τ.im`. -/
theorem theta3_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 τ = ∑' n : ℤ, cexp (π * I * (n : ℂ) ^ 2 * τ) :=
  (hasSum_theta3 hτ).tsum_eq.symm

/-- The series form as a `tsum`: `θ₄(τ) = ∑' n : ℤ, (-1)ⁿ exp(πi n² τ)` for `0 < τ.im`. -/
theorem theta4_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 τ = ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * τ) :=
  (hasSum_theta4 hτ).tsum_eq.symm

/-- The series form as a `tsum`: `θ₂(τ) = ∑' n : ℤ, exp(πi (n+½)² τ)` for `0 < τ.im`. -/
theorem theta2_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 τ = ∑' n : ℤ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) :=
  (hasSum_theta2 hτ).tsum_eq.symm

/-- `θ₃` is Mathlib's one-variable `jacobiTheta` (on all of `ℂ`). -/
theorem theta3_eq_jacobiTheta (τ : ℂ) : theta3 τ = jacobiTheta τ :=
  (jacobiTheta_eq_jacobiTheta₂ τ).symm

/-! ## `T` laws (`τ ↦ τ + 1`), valid for every `τ : ℂ` -/

/-- Termwise: shifting `τ` by `1` shifts `z` by `1/2`, because `n² ≡ n (mod 2)`. -/
theorem jacobiTheta₂_term_add_one_right (n : ℤ) (z τ : ℂ) :
    jacobiTheta₂_term n z (τ + 1) = jacobiTheta₂_term n (z + 1 / 2) τ := by
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
  have hz : n ^ 2 = n + 2 * k := by linear_combination hk
  have hc : (n : ℂ) ^ 2 = n + 2 * k := by exact_mod_cast hz
  have e : 2 * π * I * n * z + π * I * n ^ 2 * (τ + 1) =
      (2 * π * I * n * (z + 1 / 2) + π * I * n ^ 2 * τ) + k * (2 * π * I) := by
    linear_combination (π * I) * hc
  rw [jacobiTheta₂_term, jacobiTheta₂_term, e, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- `jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1/2) τ` for all `z τ : ℂ`. -/
theorem jacobiTheta₂_add_one_right (z τ : ℂ) :
    jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1 / 2) τ :=
  tsum_congr (fun n => jacobiTheta₂_term_add_one_right n z τ)

/-- `θ₃(τ+1) = θ₄(τ)`. -/
theorem theta3_add_one (τ : ℂ) : theta3 (τ + 1) = theta4 τ := by
  rw [theta3, theta4, jacobiTheta₂_add_one_right, zero_add]

/-- `θ₄(τ+1) = θ₃(τ)`. -/
theorem theta4_add_one (τ : ℂ) : theta4 (τ + 1) = theta3 τ := by
  rw [theta4, theta3, jacobiTheta₂_add_one_right,
    (by norm_num : (1 / 2 : ℂ) + 1 / 2 = 0 + 1), jacobiTheta₂_add_left]

/-- `θ₂(τ+1) = exp(πi/4) · θ₂(τ)`. -/
theorem theta2_add_one (τ : ℂ) : theta2 (τ + 1) = cexp (π * I / 4) * theta2 τ := by
  have e : (τ + 1) / 2 + 1 / 2 = τ / 2 + 1 := by ring
  have f : π * I * (τ + 1) / 4 = π * I / 4 + π * I * τ / 4 := by ring
  rw [theta2, theta2, jacobiTheta₂_add_one_right, e, jacobiTheta₂_add_left, f,
    Complex.exp_add, mul_assoc]

/-- `exp(πi/4)⁸ = 1`. -/
theorem exp_pi_mul_I_div_four_pow_eight : cexp (π * I / 4) ^ 8 = 1 := by
  rw [← Complex.exp_nat_mul]
  have e : ((8 : ℕ) : ℂ) * (π * I / 4) = 2 * π * I := by push_cast; ring
  rw [e, exp_two_pi_mul_I]

/-- `θ₂(τ+1)⁸ = θ₂(τ)⁸`. -/
theorem theta2_add_one_pow_eight (τ : ℂ) : theta2 (τ + 1) ^ 8 = theta2 τ ^ 8 := by
  rw [theta2_add_one, mul_pow, exp_pi_mul_I_div_four_pow_eight, one_mul]

/-! ## `S` laws (`τ ↦ -1/τ`) -/

/-- The principal square-root factor `(-Iτ)^(1/2)` is nonzero for `τ ≠ 0`. -/
theorem sqrt_factor_ne_zero {τ : ℂ} (hτ : τ ≠ 0) : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ))

/-- Mathlib's `jacobiTheta₂_functional_equation`, solved for the transformed side. -/
theorem jacobiTheta₂_S_eq {z τ : ℂ} (hτ : τ ≠ 0) :
    cexp (-π * I * z ^ 2 / τ) * jacobiTheta₂ (z / τ) (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta₂ z τ := by
  rw [jacobiTheta₂_functional_equation z τ, ← mul_assoc, ← mul_assoc,
    mul_one_div_cancel (sqrt_factor_ne_zero hτ), one_mul]

/-- `θ₃(-1/τ) = (-Iτ)^(1/2) · θ₃(τ)` for `τ ≠ 0`. -/
theorem theta3_S {τ : ℂ} (hτ : τ ≠ 0) :
    theta3 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * theta3 τ := by
  have h := jacobiTheta₂_S_eq (z := 0) hτ
  have e : -π * I * (0 : ℂ) ^ 2 / τ = 0 := by ring
  rw [e, Complex.exp_zero, one_mul, zero_div] at h
  rw [theta3, theta3, h]

/-- `θ₂(-1/τ) = (-Iτ)^(1/2) · θ₄(τ)` for `τ ≠ 0`. -/
theorem theta2_S {τ : ℂ} (hτ : τ ≠ 0) :
    theta2 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * theta4 τ := by
  have h := jacobiTheta₂_S_eq (z := 1 / 2) hτ
  have e1 : -1 / τ / 2 = -(1 / 2 / τ) := by ring
  have e2 : π * I * (-1 / τ) / 4 = -π * I * (1 / 2 : ℂ) ^ 2 / τ := by ring
  rw [theta2, theta4, e1, jacobiTheta₂_neg_left, e2, h]

/-- `θ₄(-1/τ) = (-Iτ)^(1/2) · θ₂(τ)` for `τ ≠ 0`. -/
theorem theta4_S {τ : ℂ} (hτ : τ ≠ 0) :
    theta4 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * theta2 τ := by
  have h := jacobiTheta₂_S_eq (z := τ / 2) hτ
  have e1 : τ / 2 / τ = 1 / 2 := by rw [div_eq_iff hτ]; ring
  have e2 : -π * I * (τ / 2) ^ 2 / τ = -(π * I * τ / 4) := by rw [div_eq_iff hτ]; ring
  rw [e1, e2, Complex.exp_neg] at h
  have hE : cexp (π * I * τ / 4) ≠ 0 := Complex.exp_ne_zero _
  rw [theta4, theta2]
  calc jacobiTheta₂ (1 / 2) (-1 / τ)
      = cexp (π * I * τ / 4) * ((cexp (π * I * τ / 4))⁻¹ * jacobiTheta₂ (1 / 2) (-1 / τ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hE, one_mul]
    _ = cexp (π * I * τ / 4) * ((-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta₂ (τ / 2) τ) := by rw [h]
    _ = (-I * τ) ^ (1 / 2 : ℂ) * (cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ) := by ring

/-! ## Eighth powers: the branch of `(-Iτ)^(1/2)` disappears -/

/-- `((x)^(1/2))⁸ = x⁴` for every `x : ℂ` (principal branch). -/
theorem cpow_half_pow_eight (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 8 = x ^ 4 := by
  rw [← cpow_nat_mul]
  have e : ((8 : ℕ) : ℂ) * (1 / 2) = ((4 : ℕ) : ℂ) := by norm_num
  rw [e, cpow_natCast]

/-- `(-Iτ)⁴ = τ⁴`. -/
theorem neg_I_mul_pow_four (τ : ℂ) : (-I * τ) ^ 4 = τ ^ 4 := by
  calc (-I * τ) ^ 4 = I ^ 4 * τ ^ 4 := by ring
    _ = τ ^ 4 := by rw [I_pow_four, one_mul]

/-- `((-Iτ)^(1/2))⁸ = τ⁴`. -/
theorem sqrt_factor_pow_eight (τ : ℂ) : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 8 = τ ^ 4 := by
  rw [cpow_half_pow_eight, neg_I_mul_pow_four]

theorem im_pos_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : τ ≠ 0 := by
  rintro rfl
  simp at hτ

/-- `θ₃(-1/τ)⁸ = τ⁴ · θ₃(τ)⁸` for `0 < τ.im`. -/
theorem theta3_S_pow_eight {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 (-1 / τ) ^ 8 = τ ^ 4 * theta3 τ ^ 8 := by
  rw [theta3_S (im_pos_ne_zero hτ), mul_pow, sqrt_factor_pow_eight]

/-- `θ₂(-1/τ)⁸ = τ⁴ · θ₄(τ)⁸` for `0 < τ.im`. -/
theorem theta2_S_pow_eight {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 (-1 / τ) ^ 8 = τ ^ 4 * theta4 τ ^ 8 := by
  rw [theta2_S (im_pos_ne_zero hτ), mul_pow, sqrt_factor_pow_eight]

/-- `θ₄(-1/τ)⁸ = τ⁴ · θ₂(τ)⁸` for `0 < τ.im`. -/
theorem theta4_S_pow_eight {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 (-1 / τ) ^ 8 = τ ^ 4 * theta2 τ ^ 8 := by
  rw [theta4_S (im_pos_ne_zero hτ), mul_pow, sqrt_factor_pow_eight]

/-! ## The same laws on `ℍ` through the modular group action -/

/-- The coordinate of `S • τ` is `-1/τ`. -/
theorem coe_S_smul (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, neg_div, one_div]

/-- The coordinate of `T • τ` is `τ + 1`. -/
theorem coe_T_smul (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm]

theorem theta3_S_smul_pow_eight (τ : ℍ) :
    theta3 (ModularGroup.S • τ : ℍ) ^ 8 = (τ : ℂ) ^ 4 * theta3 τ ^ 8 := by
  rw [coe_S_smul]
  exact theta3_S_pow_eight τ.im_pos

theorem theta2_S_smul_pow_eight (τ : ℍ) :
    theta2 (ModularGroup.S • τ : ℍ) ^ 8 = (τ : ℂ) ^ 4 * theta4 τ ^ 8 := by
  rw [coe_S_smul]
  exact theta2_S_pow_eight τ.im_pos

theorem theta4_S_smul_pow_eight (τ : ℍ) :
    theta4 (ModularGroup.S • τ : ℍ) ^ 8 = (τ : ℂ) ^ 4 * theta2 τ ^ 8 := by
  rw [coe_S_smul]
  exact theta4_S_pow_eight τ.im_pos

theorem theta3_T_smul (τ : ℍ) : theta3 (ModularGroup.T • τ : ℍ) = theta4 τ := by
  rw [coe_T_smul, theta3_add_one]

theorem theta4_T_smul (τ : ℍ) : theta4 (ModularGroup.T • τ : ℍ) = theta3 τ := by
  rw [coe_T_smul, theta4_add_one]

theorem theta2_T_smul_pow_eight (τ : ℍ) :
    theta2 (ModularGroup.T • τ : ℍ) ^ 8 = theta2 τ ^ 8 := by
  rw [coe_T_smul, theta2_add_one_pow_eight]

end

end DesertOctavian.V319
