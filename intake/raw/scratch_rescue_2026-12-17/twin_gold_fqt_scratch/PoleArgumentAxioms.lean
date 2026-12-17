import Mathlib

/-!
# The pole argument

For distinct complex numbers `α i` and weights `c i`, if the power sums `S s = ∑ i, c i * α i ^ s` satisfy
`‖S s‖ ≤ C * R ^ s` for every `s ≥ 1` with `0 ≤ R`, then every `α i` with `c i ≠ 0` has `‖α i‖ ≤ R`
(`pole_argument`), and then `‖S s‖ ≤ (∑ i, ‖c i‖) * R ^ s` for every `s` (`pole_argument_bound`).

This is the abstract form of the pole argument in Lichtman's §2 (twin primes and Goldbach over `𝔽_q[T]`): the
`α i` are the distinct Frobenius eigenvalues and `c i` their grouped multiplicities, and a bound on the sums with an
unknown constant becomes a bound with the explicit constant `∑ i, ‖c i‖`. In place of the pole of
`∑ i, c i * α i * z / (1 - α i * z)` at `1 / α j`, the proof applies the polynomial `∏ i ≠ j, (X - α i)` to the
sequence `S`, which kills every term but the `j`-th (`annihilate`); the surviving term `c j * Q(α j) * α j ^ s` is
then bounded by a constant times `R ^ s`, which forces `‖α j‖ ≤ R` when `c j ≠ 0`.
-/

namespace RH.TwinGoldFqt

open Finset

/-- With `Q = ∏ i ≠ j, (X - α i)`, the combination `∑ k, Q.coeff k * S (s + k)` of the power sums
`S n = ∑ i, c i * α i ^ n` equals `c j * α j ^ s * Q(α j)`: the polynomial vanishing at every other `α i` isolates
the `j`-th term. This is the step that stands in for the pole at `1 / α j` in the pole argument. -/
theorem annihilate {ι : Type*} [Fintype ι] [DecidableEq ι] (α c : ι → ℂ) (j : ι) (s : ℕ) :
    let Q : Polynomial ℂ := ∏ i ∈ univ.erase j, (Polynomial.X - Polynomial.C (α i))
    ∑ k ∈ range (Q.natDegree + 1), Q.coeff k * ∑ i, c i * α i ^ (s + k)
      = c j * α j ^ s * Q.eval (α j) := by
  intro Q
  have hQ : ∀ i, i ≠ j → Q.eval (α i) = 0 := by
    intro i hi
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact prod_eq_zero (mem_erase.2 ⟨hi, mem_univ i⟩) (sub_self _)
  calc ∑ k ∈ range (Q.natDegree + 1), Q.coeff k * ∑ i, c i * α i ^ (s + k)
      = ∑ i, c i * α i ^ s * Q.eval (α i) := by
        simp_rw [Polynomial.eval_eq_sum_range, mul_sum, pow_add]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    _ = c j * α j ^ s * Q.eval (α j) := by
        rw [sum_eq_single j (fun i _ hi => by rw [hQ i hi, mul_zero]) (fun h => (h (mem_univ j)).elim)]

/-- If `α` is injective, `0 ≤ R`, and `‖∑ i, c i * α i ^ s‖ ≤ C * R ^ s` for every `s ≥ 1`, then every `i` with
`c i ≠ 0` has `‖α i‖ ≤ R`. This is the abstract form of the pole argument in Lichtman's §2: a power-sum bound with
any constant places every eigenvalue that occurs with nonzero weight in the disc of radius `R`. -/
theorem pole_argument {ι : Type*} [Fintype ι] (α c : ι → ℂ) (hα : Function.Injective α) {R C : ℝ} (hR : 0 ≤ R)
    (h : ∀ s : ℕ, 1 ≤ s → ‖∑ i, c i * α i ^ s‖ ≤ C * R ^ s) : ∀ i, c i ≠ 0 → ‖α i‖ ≤ R := by
  classical
  intro j hcj
  refine le_of_not_gt fun hlt => ?_
  set Q : Polynomial ℂ := ∏ i ∈ univ.erase j, (Polynomial.X - Polynomial.C (α i)) with hQdef
  have hQj : Q.eval (α j) ≠ 0 := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun he => ?_
    exact (mem_erase.1 hi).1 (hα he).symm
  set A : ℝ := ‖c j * Q.eval (α j)‖ with hAdef
  have hA : 0 < A := norm_pos_iff.2 (mul_ne_zero hcj hQj)
  set D : ℝ := ∑ k ∈ range (Q.natDegree + 1), ‖Q.coeff k‖ * (C * R ^ k) with hDdef
  set t : ℝ := ‖α j‖ with htdef
  have key : ∀ s, 1 ≤ s → A * t ^ s ≤ D * R ^ s := by
    intro s hs
    calc A * t ^ s = ‖c j * α j ^ s * Q.eval (α j)‖ := by
          rw [hAdef, htdef, norm_mul, norm_mul, norm_mul, norm_pow]; ring
      _ = ‖∑ k ∈ range (Q.natDegree + 1), Q.coeff k * ∑ i, c i * α i ^ (s + k)‖ := by
          rw [annihilate α c j s]
      _ ≤ ∑ k ∈ range (Q.natDegree + 1), ‖Q.coeff k‖ * ‖∑ i, c i * α i ^ (s + k)‖ :=
          (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
      _ ≤ ∑ k ∈ range (Q.natDegree + 1), ‖Q.coeff k‖ * (C * R ^ (s + k)) :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h _ (by omega)) (norm_nonneg _)
      _ = D * R ^ s := by
          rw [hDdef, sum_mul]; exact sum_congr rfl fun k _ => by ring
  have ht : 0 < t := hR.trans_lt hlt
  rcases le_or_gt D 0 with hD | hD
  · have h1 := key 1 le_rfl
    have : D * R ^ 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD (pow_nonneg hR 1)
    have : 0 < A * t ^ 1 := mul_pos hA (pow_pos ht 1)
    linarith
  · have hr : R / t < 1 := (div_lt_one ht).2 hlt
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hA hD) hr
    have h1 : (R / t) ^ (n + 1) ≤ (R / t) ^ n :=
      pow_le_pow_of_le_one (div_nonneg hR ht.le) hr.le (Nat.le_succ n)
    have h2 : R ^ (n + 1) / t ^ (n + 1) < A / D := by rw [← div_pow]; exact h1.trans_lt hn
    rw [div_lt_div_iff₀ (pow_pos ht _) hD] at h2
    have h3 := key (n + 1) (by omega)
    linarith

/-- Under the hypotheses of `pole_argument`, `‖∑ i, c i * α i ^ s‖ ≤ (∑ i, ‖c i‖) * R ^ s` for every `s`: the
unknown constant `C` is replaced by the explicit `∑ i, ‖c i‖`. This is the corollary of the pole argument in
Lichtman's §2 that bounds the sum at `s = 1` with an explicit constant. -/
theorem pole_argument_bound {ι : Type*} [Fintype ι] (α c : ι → ℂ) (hα : Function.Injective α) {R C : ℝ}
    (hR : 0 ≤ R) (h : ∀ s : ℕ, 1 ≤ s → ‖∑ i, c i * α i ^ s‖ ≤ C * R ^ s) (s : ℕ) :
    ‖∑ i, c i * α i ^ s‖ ≤ (∑ i, ‖c i‖) * R ^ s := by
  have hle := pole_argument α c hα hR h
  calc ‖∑ i, c i * α i ^ s‖ ≤ ∑ i, ‖c i * α i ^ s‖ := norm_sum_le _ _
    _ = ∑ i, ‖c i‖ * ‖α i‖ ^ s := by simp only [norm_mul, norm_pow]
    _ ≤ ∑ i, ‖c i‖ * R ^ s := by
        refine sum_le_sum fun i _ => ?_
        by_cases hc : c i = 0
        · simp [hc]
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hle i hc) s) (norm_nonneg _)
    _ = (∑ i, ‖c i‖) * R ^ s := by rw [sum_mul]

end RH.TwinGoldFqt
#print axioms RH.TwinGoldFqt.annihilate
#print axioms RH.TwinGoldFqt.pole_argument
#print axioms RH.TwinGoldFqt.pole_argument_bound
