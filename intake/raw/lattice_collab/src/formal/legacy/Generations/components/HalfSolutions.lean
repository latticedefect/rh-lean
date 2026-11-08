import Mathlib

open Complex Finset Polynomial

namespace Generations

/-!
# The half has many solutions, all true (2026-10-29 (49))

Owner: "but the half dimension has multiple solutions, all of which are true. Do you understand?"

* **`all_roots_anchor_prod`**: if `α^n = c` then `∏_{j<n} (1 − ζ^j α) = 1 − c` (`ζ = e^{2πi/n}`). Taken together, all `n`
  solutions of "the `n`-th part of a clock" recover the clock's offset from the anchor exactly.
  `all_roots_anchor_norm`: the same for distances, `∏_j ‖1 − ζ^j α‖ = ‖1 − c‖`. Any single root loses a factor up to
  `n` (sprint I1 (A)); all roots together lose nothing.
* **`all_signs_sum`**: summing the sign-twisted Euler factors `∏_i (1 − ε_i x_i)⁻¹` over all `2^k` sign solutions gives
  `2^k ∏_i (1 − x_i²)⁻¹`. With `x_p = p^{−s/2}` (`cpow_half_sq`: `x_p² = p^{−s}`), all half-power solutions together give
  back the full Euler product at `s`. Each solution alone is a "half".
-/

theorem all_roots_anchor_prod {n : ℕ} (hn : 0 < n) {α c : ℂ} (h : α ^ n = c) :
    ∏ j ∈ range n, (1 - Complex.exp (2 * Real.pi * I / n) ^ j * α) = 1 - c := by
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have hp := X_pow_sub_C_eq_prod hζ hn h
  have := congrArg (Polynomial.eval 1) hp
  simp only [eval_sub, eval_pow, eval_X, eval_C, one_pow, eval_prod] at this
  exact this.symm

theorem all_roots_anchor_norm {n : ℕ} (hn : 0 < n) {α c : ℂ} (h : α ^ n = c) :
    ∏ j ∈ range n, ‖1 - Complex.exp (2 * Real.pi * I / n) ^ j * α‖ = ‖1 - c‖ := by
  rw [← norm_prod, all_roots_anchor_prod hn h]

theorem all_signs_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ)
    (hx : ∀ i, x i ≠ 1 ∧ x i ≠ -1) :
    ∑ ε : ι → Bool, ∏ i, (1 - (bif ε i then x i else -x i))⁻¹ =
      2 ^ Fintype.card ι * ∏ i, (1 - x i ^ 2)⁻¹ := by
  have key : ∀ i, ∑ b : Bool, (1 - (bif b then x i else -x i))⁻¹ = 2 * (1 - x i ^ 2)⁻¹ := by
    intro i
    rw [Fintype.sum_bool]
    simp only [cond_true, cond_false]
    have h1 : (1 : ℂ) - x i ≠ 0 := sub_ne_zero.mpr (hx i).1.symm
    have h2 : (1 : ℂ) - -x i ≠ 0 := by
      rw [sub_neg_eq_add]; intro h; apply (hx i).2; linear_combination h
    have h3 : (1 : ℂ) - x i ^ 2 ≠ 0 := by
      rw [show (1 : ℂ) - x i ^ 2 = (1 - x i) * (1 - -x i) by ring]; exact mul_ne_zero h1 h2
    field_simp
    ring
  rw [← Fintype.prod_sum (fun i (b : Bool) => (1 - (bif b then x i else -x i))⁻¹)]
  rw [Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem cpow_half_sq (p : ℝ) (s : ℂ) : ((p : ℂ) ^ (-s / 2)) ^ 2 = (p : ℂ) ^ (-s) := by
  rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring

end Generations
