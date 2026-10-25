import RHClose.MovingDoubleSumConvergence

/-!
A counter-test of the proposed ANALYTIC implication, not a counterexample to
any Brandt trace formula. Every fixed entry vanishes, all entries are bounded
by one, each matrix is positive semidefinite, but a moving coefficient packet
has contraction one. Thus a summable majorant in the SAME coefficient map,
or a quantitative level estimate for that map, is indispensable.

This uses the already searched corpus reduction
Mathlib/Analysis/Normed/Group/Tannery.lean through MovingDoubleSumConvergence.
-/
namespace RHClose.September26MovingPrimeTrace

open Filter
open scoped Topology BigOperators

/-- A single rank-one error packet escaping to the current outer index. -/
def escapeError (k i j : ℕ) : ℝ := if i = k ∧ j = k then 1 else 0

theorem escapeError_fixedPair_tendsto_zero (i j : ℕ) :
    Tendsto (fun k => escapeError k i j) atTop (nhds 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with k hk
  have hne : i ≠ k := Nat.ne_of_lt hk
  simp [escapeError, hne]

theorem abs_escapeError_le_one (k i j : ℕ) :
    |escapeError k i j| ≤ 1 := by
  unfold escapeError
  split_ifs <;> norm_num

/-- Positivity of the error matrix also does not repair the missing limit. -/
theorem escapeError_contraction_nonneg (k : ℕ) (s : Finset ℕ) (c : ℕ → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * escapeError k i j := by
  classical
  have heq : (∑ i ∈ s, ∑ j ∈ s, c i * c j * escapeError k i j) =
      if k ∈ s then c k ^ 2 else 0 := by
    simp [escapeError, ite_and, pow_two]
    intro h1 h2
    exact (h1 h2).elim
  rw [heq]
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- The contraction on the moving support is identically one. -/
theorem escapeError_moving_contraction (k : ℕ) :
    (∑ i ∈ ({k} : Finset ℕ), ∑ j ∈ ({k} : Finset ℕ),
      escapeError k i j) = 1 := by
  rw [Finset.sum_singleton, Finset.sum_singleton]
  simp [escapeError]

/-- Fixed-entry decay and a uniform entry bound do not imply moving decay. -/
theorem escapeError_moving_not_tendsto_zero :
    ¬ Tendsto (fun k => ∑ i ∈ ({k} : Finset ℕ),
      ∑ j ∈ ({k} : Finset ℕ), escapeError k i j) atTop (nhds 0) := by
  simp only [escapeError_moving_contraction]
  intro h
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at h10

end RHClose.September26MovingPrimeTrace

#print axioms RHClose.September26MovingPrimeTrace.escapeError_fixedPair_tendsto_zero
#print axioms RHClose.September26MovingPrimeTrace.abs_escapeError_le_one
#print axioms RHClose.September26MovingPrimeTrace.escapeError_contraction_nonneg
#print axioms RHClose.September26MovingPrimeTrace.escapeError_moving_contraction
#print axioms RHClose.September26MovingPrimeTrace.escapeError_moving_not_tendsto_zero
