import RiemannHypothesis.Collapse

/-!
At `x = 2.99` the Dirichlet kernel is a single cosine.

`dirichletKernel x τ = Σ_{2 ≤ n ≤ x} Λ(n) n^{−1/2} cos(τ log n)`. Since
`⌊2.99⌋ = 2`, only `n = 2` survives, and `Λ(2) = log 2`:

    dirichletKernel (2.99) τ = (log 2 / √2) · cos(τ · log 2).

Every entry of the `(1, 2.99]` band's 45×45 pencil `hML` runs through
`collapsedMultiplier = archKernel − 2·dirichletKernel`, so this replaces a
prime sum by one explicit cosine in all 1035 of them.
-/

namespace RHClose.Verification.DirichletKernel299

open RiemannHypothesis RiemannHypothesis.Collapse

theorem floor_299 : ⌊(299 / 100 : ℝ)⌋₊ = 2 := by
  rw [Nat.floor_eq_iff (by norm_num)]
  constructor <;> norm_num

/-- **The single-term form.** -/
theorem dirichletKernel_299 (τ : ℝ) :
    dirichletKernel (299 / 100) τ =
      Real.log 2 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.cos (τ * Real.log 2) := by
  unfold dirichletKernel
  rw [floor_299]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num

/-- The collapsed multiplier at `2.99`, with the prime leg explicit. -/
theorem collapsedMultiplier_299 (τ : ℝ) :
    collapsedMultiplier (299 / 100) τ =
      archKernel τ -
        2 * (Real.log 2 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.cos (τ * Real.log 2)) := by
  unfold collapsedMultiplier
  rw [dirichletKernel_299]

end RHClose.Verification.DirichletKernel299

#print axioms RHClose.Verification.DirichletKernel299.floor_299
#print axioms RHClose.Verification.DirichletKernel299.dirichletKernel_299
#print axioms RHClose.Verification.DirichletKernel299.collapsedMultiplier_299
