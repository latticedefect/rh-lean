import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Soundness of a congruence + diagonal-dominance PSD certificate, with interval entries

Brick 1 of kernel-certifying the `(1, 2.99]` band pencil `hML` (plan Phase 3). The arb certificate
(receipt 259) checks Gershgorin dominance of `Vᵀ(M − lam·W)V` for a rational `V`; this file proves, in the
kernel, that such a check implies the pencil inequality, also when `M` is known only up to entrywise
radii. No numerics here.

* `quadForm_nonneg_of_dominant`: a symmetric real matrix with `∑ⱼ |Bᵢⱼ| ≤ 2 Bᵢᵢ` for every `i` has
  `∑ᵢⱼ xᵢ Bᵢⱼ xⱼ ≥ 0` (termwise `2|xᵢxⱼ| ≤ xᵢ² + xⱼ²`).
* `dominant_of_perturbation`: dominance of the centre with margin `E` survives any `|C − C₀| ≤ E`.
* `quadForm_nonneg_of_congruence`: if `Vᵀ A V` is dominant and `V` is surjective, `A`'s form is ≥ 0.

Shown search (2026-09-26): `LDL`, `Cholesky`, `Gershgorin`, `diagonally dominant`, `DiagDominant`,
`posDef_of_` in the five trees: `ClassicalRH/DelignePSD167Kernel.lean` (rational LDLᵀ, 15×15, `norm_num`),
no dominance-to-PSD lemma; Mathlib has `Matrix.eigenvalue_mem_ball` and `det_ne_zero_of_sum_row_lt_diag`
(`Mathlib/LinearAlgebra/Matrix/Gershgorin.lean`), no quadratic-form version. Built here, elementary.
-/

namespace RHClose.PSDCertificate

open Matrix BigOperators

variable {n : Type*} [Fintype n]

/-- The quadratic form `∑ᵢⱼ xᵢ Bᵢⱼ xⱼ`. -/
def quadForm (B : Matrix n n ℝ) (x : n → ℝ) : ℝ := ∑ i, ∑ j, x i * B i j * x j

/-- **Diagonal dominance gives a nonnegative form.** -/
theorem quadForm_nonneg_of_dominant (B : Matrix n n ℝ) (hsymm : ∀ i j, B i j = B j i)
    (hdd : ∀ i, ∑ j, |B i j| ≤ 2 * B i i) (x : n → ℝ) : 0 ≤ quadForm B x := by
  classical
  have hterm : ∀ i j, -(|B i j| * x i ^ 2) - |B i j| * x j ^ 2 +
      (if i = j then 2 * (B i i + |B i i|) * x i ^ 2 else 0) ≤ 2 * (x i * B i j * x j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [if_true]; nlinarith [abs_nonneg (B i i)]
    · simp only [hij, if_false, add_zero]
      have h1 : -(|B i j| * |x i * x j|) ≤ x i * B i j * x j := by
        have := neg_abs_le (B i j * (x i * x j)); rw [abs_mul] at this; nlinarith
      have h2 : 2 * |x i * x j| ≤ x i ^ 2 + x j ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      nlinarith [abs_nonneg (B i j), mul_le_mul_of_nonneg_left h2 (abs_nonneg (B i j))]
  have hsum : ∑ i, ∑ j, (-(|B i j| * x i ^ 2) - |B i j| * x j ^ 2 +
      (if i = j then 2 * (B i i + |B i i|) * x i ^ 2 else 0)) ≤
      ∑ i, ∑ j, 2 * (x i * B i j * x j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have hq : ∑ i, ∑ j, 2 * (x i * B i j * x j) = 2 * quadForm B x := by
    unfold quadForm; simp only [Finset.mul_sum]
  have hsw : ∑ i, ∑ j, |B i j| * x j ^ 2 = ∑ i, ∑ j, |B i j| * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm j i]
  have hite : ∀ i, ∑ j, (if i = j then 2 * (B i i + |B i i|) * x i ^ 2 else 0) =
      2 * (B i i + |B i i|) * x i ^ 2 := fun i => by simp
  have hL : ∑ i, ∑ j, (-(|B i j| * x i ^ 2) - |B i j| * x j ^ 2 +
      (if i = j then 2 * (B i i + |B i i|) * x i ^ 2 else 0)) =
      -(∑ i, ∑ j, |B i j| * x i ^ 2) - (∑ i, ∑ j, |B i j| * x j ^ 2) +
        ∑ i, 2 * (B i i + |B i i|) * x i ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hite]
  have hS : ∑ i, ∑ j, |B i j| * x i ^ 2 = ∑ i, x i ^ 2 * ∑ j, |B i j| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hnn : 0 ≤ ∑ i, (2 * (B i i + |B i i|) * x i ^ 2 - 2 * (x i ^ 2 * ∑ j, |B i j|)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hBii : 0 ≤ B i i := by
      have := hdd i
      have : 0 ≤ ∑ j, |B i j| := Finset.sum_nonneg fun j _ => abs_nonneg _
      linarith
    rw [abs_of_nonneg hBii]
    have := hdd i
    nlinarith [sq_nonneg (x i), mul_le_mul_of_nonneg_left this (sq_nonneg (x i))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hnn
  rw [hL, hsw, hS] at hsum
  rw [hq] at hsum
  linarith

/-- **Dominance survives bounded perturbations.** -/
theorem dominant_of_perturbation (C C₀ E : Matrix n n ℝ) (hE : ∀ i j, |C i j - C₀ i j| ≤ E i j)
    (hcheck : ∀ i, ∑ j, (|C₀ i j| + E i j) ≤ 2 * (C₀ i i - E i i)) :
    ∀ i, ∑ j, |C i j| ≤ 2 * C i i := by
  intro i
  have hrow : ∑ j, |C i j| ≤ ∑ j, (|C₀ i j| + E i j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have := hE i j
    have h' : |C i j| ≤ |C₀ i j| + |C i j - C₀ i j| := by
      calc |C i j| = |C₀ i j + (C i j - C₀ i j)| := by ring_nf
        _ ≤ |C₀ i j| + |C i j - C₀ i j| := abs_add_le _ _
    linarith
  have hdiag : C₀ i i - E i i ≤ C i i := by
    have := hE i i
    have := neg_abs_le (C i i - C₀ i i)
    linarith
  linarith [hcheck i]

theorem quadForm_eq_dotProduct (B : Matrix n n ℝ) (x : n → ℝ) :
    quadForm B x = x ⬝ᵥ (B *ᵥ x) := by
  unfold quadForm
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The congruence identity for the form. -/
theorem quadForm_mulVec (A V : Matrix n n ℝ) (y : n → ℝ) :
    quadForm A (V *ᵥ y) = quadForm (Vᵀ * A * V) y := by
  rw [quadForm_eq_dotProduct, quadForm_eq_dotProduct, mulVec_mulVec]
  calc (V *ᵥ y) ⬝ᵥ ((A * V) *ᵥ y) = ((A * V) *ᵥ y) ⬝ᵥ (V *ᵥ y) := dotProduct_comm _ _
    _ = (((A * V) *ᵥ y) ᵥ* V) ⬝ᵥ y := dotProduct_mulVec _ _ _
    _ = y ⬝ᵥ (((A * V) *ᵥ y) ᵥ* V) := dotProduct_comm _ _
    _ = y ⬝ᵥ (Vᵀ *ᵥ ((A * V) *ᵥ y)) := by rw [mulVec_transpose]
    _ = y ⬝ᵥ ((Vᵀ * A * V) *ᵥ y) := by rw [mulVec_mulVec, Matrix.mul_assoc]

/-- **The certificate's conclusion.** If `Vᵀ A V` is dominant and `V` is surjective, `A`'s form is
nonnegative everywhere. -/
theorem quadForm_nonneg_of_congruence (A V : Matrix n n ℝ) (hsymm : ∀ i j, A i j = A j i)
    (hV : Function.Surjective (V *ᵥ ·))
    (hdd : ∀ i, ∑ j, |(Vᵀ * A * V) i j| ≤ 2 * (Vᵀ * A * V) i i) (x : n → ℝ) :
    0 ≤ quadForm A x := by
  obtain ⟨y, rfl⟩ := hV x
  rw [quadForm_mulVec]
  have hAt : Aᵀ = A := by ext i j; exact hsymm j i
  have hBt : (Vᵀ * A * V)ᵀ = Vᵀ * A * V := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAt,
      Matrix.mul_assoc]
  refine quadForm_nonneg_of_dominant _ (fun i j => ?_) hdd y
  have := congrFun (congrFun hBt j) i
  simpa [Matrix.transpose_apply] using this

end RHClose.PSDCertificate

#print axioms RHClose.PSDCertificate.quadForm_nonneg_of_dominant
#print axioms RHClose.PSDCertificate.dominant_of_perturbation
#print axioms RHClose.PSDCertificate.quadForm_mulVec
#print axioms RHClose.PSDCertificate.quadForm_nonneg_of_congruence
