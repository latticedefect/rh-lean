-- MOVED from intake/raw/plans_2026-11-07/weil_deligne/RamanujanFromDeligne.lean@b7e95cc6c (whole file, raw).
import Vendor.Whole.Nov07.AxiommathStacks.PositiveExponentialSums
/-! ## Test (rh-lean, 2026-11-07): Deligne's Lemme 1.5.2 at a Brandt level.
Cited: AxiomMath/Stacks @ 012108f, `StacksFrontier/AlgebraicGeometry/EtaleCohomology/Trace/PositiveExponentialSums.lean`
(Deligne, Weil II, Lemme 1.5.2). Not part of the build. -/

open Filter in
/-- If the Satake parameters `α k, β k` of the cusp eigenvalues at `ℓ` satisfy, against a family `a` bounded by `√ℓ`,
`Re (∑ a i ^ n - ∑ (α k ^ n + β k ^ n)) ≥ 0` for all large `n`, then every cusp eigenvalue `α k + β k` has absolute value
at most `2 √ℓ` (the `ramanujan` field's eigenvalue form). -/
theorem test_ramanujan_of_power_sum_positivity {ι κ : Type*} [Fintype ι] [Fintype κ] {ℓ : ℕ}
    (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ Real.sqrt ℓ) (α β : κ → ℂ)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 ≤ (∑ i, a i ^ n - ∑ k, (α k ^ n + β k ^ n)).re) (k : κ) :
    ‖α k + β k‖ ≤ 2 * Real.sqrt ℓ := by
  have h' : ∀ᶠ n : ℕ in atTop, 0 ≤ (∑ i, a i ^ n - ∑ j, (Sum.elim α β j) ^ n).re := by
    filter_upwards [hpos] with n hn
    simpa [Fintype.sum_sum_type, Finset.sum_add_distrib] using hn
  have hb := fun j => Stacks.EtaleCohomology.norm_le_of_eventually_re_sum_pow_sub_sum_pow_nonneg
    (Real.sqrt_nonneg _) ha h' j
  have h1 : ‖α k‖ ≤ Real.sqrt ℓ := by simpa using hb (Sum.inl k)
  have h2 : ‖β k‖ ≤ Real.sqrt ℓ := by simpa using hb (Sum.inr k)
  calc ‖α k + β k‖ ≤ ‖α k‖ + ‖β k‖ := norm_add_le _ _
    _ ≤ 2 * Real.sqrt ℓ := by linarith

