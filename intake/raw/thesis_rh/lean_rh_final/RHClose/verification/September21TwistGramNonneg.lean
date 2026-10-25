import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic

/-!
The twisted Gram is a sum of two squares.

`TwistedVEdgeTrace.twistKernel γ i j = cos (γ (log nᵢ − log nⱼ))`, and the two
factors it multiplies are Gram matrices: `Tr(Vᵢ Vⱼ)` in the Frobenius inner
product and `⟪vᵢ, vⱼ⟫`. Their entrywise product is again a Gram — of the
pointwise products `w i k = (Vᵢ)_{ab}(vᵢ)_c` on the combined index — so no
Schur product theorem is needed (Mathlib has none; `Hadamard.lean` carries no
positivity).

Splitting `cos (x − y) = cos x cos y + sin x sin y` gives

    Σᵢⱼ cos(γLᵢ − γLⱼ) ⟨wᵢ, wⱼ⟩ = ‖Σᵢ cos(γLᵢ) wᵢ‖² + ‖Σᵢ sin(γLᵢ) wᵢ‖² ≥ 0.

This file proves that identity and its nonnegativity, abstractly. It does not
prove `finiteResidual ≥ 0`: the sign of the cusp term is not its size.
-/

namespace RHClose.Verification.TwistGramNonneg

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- One square, written as a double sum. -/
theorem sq_sum_eq (w : ι → κ → ℝ) (a : ι → ℝ) (k : κ) :
    (∑ i, a i * w i k) ^ 2 = ∑ i, ∑ j, (a i * w i k) * (a j * w j k) := by
  rw [sq, Finset.sum_mul_sum]

/-- **The twisted Gram splits into two squares.** -/
theorem twist_gram_eq_two_squares (w : ι → κ → ℝ) (L : ι → ℝ) (γ : ℝ) :
    ∑ i, ∑ j, Real.cos (γ * L i - γ * L j) * ∑ k, w i k * w j k =
      (∑ k, (∑ i, Real.cos (γ * L i) * w i k) ^ 2) +
        ∑ k, (∑ i, Real.sin (γ * L i) * w i k) ^ 2 := by
  set c : ι → ℝ := fun i => Real.cos (γ * L i) with hc
  set sn : ι → ℝ := fun i => Real.sin (γ * L i) with hsn
  have hrhs : (∑ k, (∑ i, c i * w i k) ^ 2) + ∑ k, (∑ i, sn i * w i k) ^ 2
      = ∑ k, ∑ i, ∑ j,
          ((c i * w i k) * (c j * w j k) + (sn i * w i k) * (sn j * w j k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sq_sum_eq w c k, sq_sum_eq w sn k, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
  have swap : ∀ G : ι → ι → κ → ℝ,
      (∑ k, ∑ i, ∑ j, G i j k) = ∑ i, ∑ j, ∑ k, G i j k := by
    intro G
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_comm
  rw [hrhs, swap]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.cos_sub, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp only [hc, hsn]; ring

/-- **Hence the twisted Gram is nonnegative**, for every twist parameter. -/
theorem twist_gram_nonneg (w : ι → κ → ℝ) (L : ι → ℝ) (γ : ℝ) :
    0 ≤ ∑ i, ∑ j, Real.cos (γ * L i - γ * L j) * ∑ k, w i k * w j k := by
  rw [twist_gram_eq_two_squares]
  positivity

/-- The same with a nonnegative outer scalar, as the level factor
`12/(p−1)` enters. -/
theorem scaled_twist_gram_nonneg (c : ℝ) (hc : 0 ≤ c)
    (w : ι → κ → ℝ) (L : ι → ℝ) (γ : ℝ) :
    0 ≤ c * ∑ i, ∑ j, Real.cos (γ * L i - γ * L j) * ∑ k, w i k * w j k :=
  mul_nonneg hc (twist_gram_nonneg w L γ)


/-! ## Diagonal dominance: a size bound uniform in the twist -/

section Dominance

variable [DecidableEq ι]

/-- The twisted Gram splits into its diagonal, which `twistKernel γ i i = 1`
leaves untwisted, and an off-diagonal remainder. -/
theorem twist_gram_eq_diag_add_off (w : ι → κ → ℝ) (L : ι → ℝ) (γ : ℝ) :
    ∑ i, ∑ j, Real.cos (γ * L i - γ * L j) * ∑ k, w i k * w j k =
      (∑ i, ∑ k, w i k * w i k) +
        ∑ i, ∑ j ∈ Finset.univ.erase i,
          Real.cos (γ * L i - γ * L j) * ∑ k, w i k * w j k := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  rw [sub_self, Real.cos_zero, one_mul]

/-- **A size bound uniform in the twist parameter.** For EVERY `γ` the Gram is
at least its diagonal minus the absolute off-diagonal mass. -/
theorem twist_gram_ge_diag_sub_off (w : ι → κ → ℝ) (L : ι → ℝ) (γ : ℝ) :
    (∑ i, ∑ k, w i k * w i k) -
        ∑ i, ∑ j ∈ Finset.univ.erase i, |∑ k, w i k * w j k| ≤
      ∑ i, ∑ j, Real.cos (γ * L i - γ * L j) * ∑ k, w i k * w j k := by
  have hterm : ∀ i : ι, ∀ j ∈ Finset.univ.erase i,
      -|∑ k, w i k * w j k| ≤
        Real.cos (γ * L i - γ * L j) * ∑ k, w i k * w j k := by
    intro i j _
    have habs : |Real.cos (γ * L i - γ * L j) * ∑ k, w i k * w j k| ≤
        |∑ k, w i k * w j k| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (Real.abs_cos_le_one (γ * L i - γ * L j))
    linarith [(abs_le.mp habs).1, neg_abs_le (∑ k, w i k * w j k)]
  have key : ∑ i, ∑ j ∈ Finset.univ.erase i, (-|∑ k, w i k * w j k|) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        Real.cos (γ * L i - γ * L j) * ∑ k, w i k * w j k :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum (hterm i)
  have hneg : ∑ i, ∑ j ∈ Finset.univ.erase i, (-|∑ k, w i k * w j k|) =
      -∑ i, ∑ j ∈ Finset.univ.erase i, |∑ k, w i k * w j k| := by
    simp
  rw [twist_gram_eq_diag_add_off]
  rw [hneg] at key
  linarith

/-- **Diagonal dominance gives strict positivity, uniformly in `γ`.** -/
theorem twist_gram_pos_of_dominant (w : ι → κ → ℝ) (L : ι → ℝ) (γ : ℝ)
    (hdom : ∑ i, ∑ j ∈ Finset.univ.erase i, |∑ k, w i k * w j k| <
      ∑ i, ∑ k, w i k * w i k) :
    0 < ∑ i, ∑ j, Real.cos (γ * L i - γ * L j) * ∑ k, w i k * w j k := by
  have := twist_gram_ge_diag_sub_off w L γ
  linarith

end Dominance

end RHClose.Verification.TwistGramNonneg

#print axioms RHClose.Verification.TwistGramNonneg.twist_gram_eq_two_squares
#print axioms RHClose.Verification.TwistGramNonneg.twist_gram_nonneg
#print axioms RHClose.Verification.TwistGramNonneg.scaled_twist_gram_nonneg
#print axioms RHClose.Verification.TwistGramNonneg.twist_gram_eq_diag_add_off
#print axioms RHClose.Verification.TwistGramNonneg.twist_gram_ge_diag_sub_off
#print axioms RHClose.Verification.TwistGramNonneg.twist_gram_pos_of_dominant
