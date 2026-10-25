module
public import SpherePacking.ModularForms.JacobiTheta

/-!
# The Klein `j`-invariant, from `H₂, H₃, H₄`

Wikipedia (`j`-invariant, "Expressions in terms of theta functions"): with
`a = θ₂(q), b = θ₃(q), c = θ₄(q)`,

  `j(τ) = 32 (a⁸ + b⁸ + c⁸)³ / (abc)⁸`.

Since `H₂ = Θ₂⁴, H₃ = Θ₃⁴, H₄ = Θ₄⁴` (`JacobiTheta.lean`), `a⁸ = H₂²` etc. and
`(abc)⁸ = (H₂ H₃ H₄)²`, so the same formula reads

  `j(τ) = 32 (H₂² + H₃² + H₄²)³ / (H₂ H₃ H₄)²`

entirely in terms of objects already proved sorry-free in `JacobiTheta.lean`. This file
defines `kleinJ` by that formula and proves it is `S`- and `T`-invariant (weight 0,
matching the classical fact that `j` is a level-1 modular *function*, not merely a
form) directly from `H₂_S_action`, `H₃_S_action`, `H₄_S_action` and their `T`-siblings
— no new theta-function analysis, only algebra on facts already in the tree.
-/

open UpperHalfPlane hiding I
open Complex Real ModularGroup ModularForm SlashAction

noncomputable section

/-- The Klein `j`-invariant, `32(H₂² + H₃² + H₄²)³ / (H₂ H₃ H₄)²`. -/
@[expose] public def kleinJ (τ : ℍ) : ℂ :=
  32 * (H₂ τ ^ 2 + H₃ τ ^ 2 + H₄ τ ^ 2) ^ 3 / (H₂ τ * H₃ τ * H₄ τ) ^ 2

/-- Pointwise value of `H₂` at `S • τ`, from `H₂_S_action` (weight 2). -/
private theorem H₂_at_S (τ : ℍ) : H₂ (S • τ) = -(τ : ℂ) ^ 2 * H₄ τ := by
  have h := congrFun H₂_S_action τ
  rw [modular_slash_S_apply, ← UpperHalfPlane.modular_S_smul] at h
  simp only [Pi.neg_apply] at h
  have hτne : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have key : H₂ (S • τ) = -H₄ τ * (τ : ℂ) ^ (2 : ℤ) := by
    have h2 : H₂ (S • τ) * (τ : ℂ) ^ (-2 : ℤ) * (τ : ℂ) ^ (2 : ℤ)
        = -H₄ τ * (τ : ℂ) ^ (2 : ℤ) := by rw [h]
    rwa [mul_assoc, ← zpow_add₀ hτne, show (-2 : ℤ) + 2 = 0 by ring, zpow_zero, mul_one] at h2
  rw [key, zpow_two]; ring

/-- Pointwise value of `H₃` at `S • τ`, from `H₃_S_action` (weight 2). -/
private theorem H₃_at_S (τ : ℍ) : H₃ (S • τ) = -(τ : ℂ) ^ 2 * H₃ τ := by
  have h := congrFun H₃_S_action τ
  rw [modular_slash_S_apply, ← UpperHalfPlane.modular_S_smul] at h
  simp only [Pi.neg_apply] at h
  have hτne : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have key : H₃ (S • τ) = -H₃ τ * (τ : ℂ) ^ (2 : ℤ) := by
    have h2 : H₃ (S • τ) * (τ : ℂ) ^ (-2 : ℤ) * (τ : ℂ) ^ (2 : ℤ)
        = -H₃ τ * (τ : ℂ) ^ (2 : ℤ) := by rw [h]
    rwa [mul_assoc, ← zpow_add₀ hτne, show (-2 : ℤ) + 2 = 0 by ring, zpow_zero, mul_one] at h2
  rw [key, zpow_two]; ring

/-- Pointwise value of `H₄` at `S • τ`, from `H₄_S_action` (weight 2). -/
private theorem H₄_at_S (τ : ℍ) : H₄ (S • τ) = -(τ : ℂ) ^ 2 * H₂ τ := by
  have h := congrFun H₄_S_action τ
  rw [modular_slash_S_apply, ← UpperHalfPlane.modular_S_smul] at h
  simp only [Pi.neg_apply] at h
  have hτne : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have key : H₄ (S • τ) = -H₂ τ * (τ : ℂ) ^ (2 : ℤ) := by
    have h2 : H₄ (S • τ) * (τ : ℂ) ^ (-2 : ℤ) * (τ : ℂ) ^ (2 : ℤ)
        = -H₂ τ * (τ : ℂ) ^ (2 : ℤ) := by rw [h]
    rwa [mul_assoc, ← zpow_add₀ hτne, show (-2 : ℤ) + 2 = 0 by ring, zpow_zero, mul_one] at h2
  rw [key, zpow_two]; ring

/-- **`kleinJ` is `S`-invariant**: the weight-`12` automorphy factors from
`H₂, H₃, H₄` (each weight `2`, combined at total degree `12` in both numerator and
denominator) cancel exactly, leaving `kleinJ` genuinely weight `0`. -/
public theorem kleinJ_S_smul (τ : ℍ) : kleinJ (S • τ) = kleinJ τ := by
  unfold kleinJ
  rw [H₂_at_S, H₃_at_S, H₄_at_S]
  have hτne : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hHne : (H₂ τ * H₃ τ * H₄ τ) ≠ 0 := H₂_mul_H₃_mul_H₄_ne_zero τ
  have hτ2ne : (τ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hτne
  field_simp
  ring

/-- Pointwise value of `H₂` at `T • τ`, from `H₂_T_action` (weight 2, no automorphy
factor since `denom T z = 1`). -/
private theorem H₂_at_T (τ : ℍ) : H₂ (T • τ) = -H₂ τ := by
  have h := congrFun H₂_T_action τ
  rw [modular_slash_T_apply, ← UpperHalfPlane.modular_T_smul] at h
  simpa using h

/-- Pointwise value of `H₃` at `T • τ`, from `H₃_T_action`. -/
private theorem H₃_at_T (τ : ℍ) : H₃ (T • τ) = H₄ τ := by
  have h := congrFun H₃_T_action τ
  rwa [modular_slash_T_apply, ← UpperHalfPlane.modular_T_smul] at h

/-- Pointwise value of `H₄` at `T • τ`, from `H₄_T_action`. -/
private theorem H₄_at_T (τ : ℍ) : H₄ (T • τ) = H₃ τ := by
  have h := congrFun H₄_T_action τ
  rwa [modular_slash_T_apply, ← UpperHalfPlane.modular_T_smul] at h

/-- **`kleinJ` is `T`-invariant**: `H₂` flips sign (squared away) and `H₃, H₄` swap
(symmetric in the formula), so `kleinJ` is untouched. -/
public theorem kleinJ_T_smul (τ : ℍ) : kleinJ (T • τ) = kleinJ τ := by
  unfold kleinJ
  rw [H₂_at_T, H₃_at_T, H₄_at_T]
  ring_nf
