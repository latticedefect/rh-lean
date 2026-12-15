-- MOVED from intake/raw/plans_2026-11-07/weil_positivity/L1.lean@b75b7a677 (whole file, raw).
import Mathlib
open Module

/-- L1a: a symmetric operator on a finite-dimensional complex inner product space whose eigenvalues all have absolute
value at most `c` has `|⟪x, T x⟫| ≤ c ‖x‖²`. -/
theorem norm_inner_le_of_eigenvalues_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {c : ℝ}
    (hc : ∀ μ : ℂ, Module.End.HasEigenvalue T μ → ‖μ‖ ≤ c) (x : E) :
    ‖inner ℂ x (T x)‖ ≤ c * ‖x‖ ^ 2 := by
  set b := hT.eigenvectorBasis rfl
  set lam := hT.eigenvalues (rfl : finrank ℂ E = finrank ℂ E)
  have hterm : ∀ i, inner ℂ (b i) (T x) = (lam i : ℂ) * inner ℂ (b i) x := by
    intro i
    rw [← hT (b i) x, hT.apply_eigenvectorBasis, inner_smul_left, RCLike.conj_ofReal]
    rfl
  have hsum : inner ℂ x (T x) = ∑ i, inner ℂ x (b i) * ((lam i : ℂ) * inner ℂ (b i) x) := by
    rw [← b.sum_inner_mul_inner x (T x)]
    exact Finset.sum_congr rfl fun i _ => by rw [hterm]
  rw [hsum, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, norm_inner_symm x (b i)]
  have hl : ‖(lam i : ℂ)‖ ≤ c := hc _ (hT.hasEigenvalue_eigenvalues rfl i)
  nlinarith [norm_nonneg (inner ℂ (b i) x), norm_nonneg ((lam i : ℂ)), sq_nonneg ‖inner ℂ (b i) x‖]

#print axioms norm_inner_le_of_eigenvalues_le
