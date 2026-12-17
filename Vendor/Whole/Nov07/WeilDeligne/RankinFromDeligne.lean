-- MOVED from intake/raw/plans_2026-11-07/weil_deligne/RankinFromDeligne.lean@b7e95cc6c (whole file, raw).
import Vendor.Whole.Nov07.AxiommathStacks.PositiveExponentialSums
/-! ## Test (rh-lean, 2026-11-07): Deligne's Lemme 1.5.2 in Rankin form at a Brandt level.
Cited: AxiomMath/Stacks @ 012108f, `StacksFrontier/AlgebraicGeometry/EtaleCohomology/Trace/PositiveExponentialSums.lean`,
`Stacks.EtaleCohomology.norm_le_of_forall_rankin` (Deligne, Weil II, Lemme 1.5.2). Not part of the build. -/

open Filter in
/-- Let `α f, β f` be the Satake parameters at `ℓ` of the cusp eigenforms `f`, with every `α f ^ n + β f ^ n` real. If
for every `i ≥ 1` and all large `n` the cusp sum `∑ f (α f ^ n + β f ^ n) ^ (2 i)` is at most the real part of a
power-sum difference `∑ (A i) ^ n - ∑ (B i) ^ n` whose first family is bounded by `ℓ ^ (1 + i)`, then every `α f`,
`β f` has absolute value at most `√ℓ`, and every cusp eigenvalue `α f + β f` at most `2 √ℓ`. -/
theorem test_ramanujan_of_rankin {κ : Type*} [Fintype κ] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α β : κ → ℂ) (hreal : ∀ f (n : ℕ), (α f ^ n + β f ^ n).im = 0)
    (A B : ℕ → Multiset ℂ) (hA : ∀ i, ∀ a ∈ A i, ‖a‖ ≤ (ℓ : ℝ) ^ ((1 : ℝ) + i))
    (h : ∀ i, 0 < i → ∀ᶠ n : ℕ in atTop,
      (∑ f, (α f ^ n + β f ^ n) ^ (2 * i)).re ≤
        (((A i).map (· ^ n)).sum - ((B i).map (· ^ n)).sum).re) (f : κ) :
    ‖α f‖ ≤ Real.sqrt ℓ ∧ ‖β f‖ ≤ Real.sqrt ℓ ∧ ‖α f + β f‖ ≤ 2 * Real.sqrt ℓ := by
  classical
  have hq : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hnn : ∀ g (n i : ℕ), 0 ≤ ((α g ^ n + β g ^ n) ^ (2 * i)).re := by
    intro g n i
    have ht : α g ^ n + β g ^ n = (((α g ^ n + β g ^ n).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [hreal g n])
    rw [ht, ← Complex.ofReal_pow, Complex.ofReal_re, pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  let α' : Fin 2 → ℂ := ![α f, β f]
  have key : ∀ i, 0 < i → ∀ᶠ n : ℕ in atTop, ((1 : ℕ) : ℝ) * ((∑ j, α' j ^ n) ^ (2 * i)).re ≤
      (((A i).map (· ^ (1 * n))).sum - ((B i).map (· ^ (1 * n))).sum).re := by
    intro i hi
    filter_upwards [h i hi] with n hn
    have hsum : ∑ j, α' j ^ n = α f ^ n + β f ^ n := by simp [α', Fin.sum_univ_two]
    rw [hsum, Nat.cast_one, one_mul, one_mul]
    refine le_trans ?_ hn
    rw [Complex.re_sum]
    exact Finset.single_le_sum (f := fun g => ((α g ^ n + β g ^ n) ^ (2 * i)).re)
      (fun g _ => hnn g n i) (Finset.mem_univ f)
  have hA' : ∀ i, ∀ a ∈ A i, ‖a‖ ≤ (ℓ : ℝ) ^ (1 + (i : ℝ) * 1) := by
    intro i a ha; rw [mul_one]; exact hA i a ha
  have hb := fun j => Stacks.EtaleCohomology.norm_le_of_forall_rankin (α := α') one_pos hq A B hA' key j
  have hs : (ℓ : ℝ) ^ (2⁻¹ : ℝ) = Real.sqrt ℓ := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have h1 : ‖α f‖ ≤ Real.sqrt ℓ := by simpa [α', hs] using hb 0
  have h2 : ‖β f‖ ≤ Real.sqrt ℓ := by simpa [α', hs] using hb 1
  refine ⟨h1, h2, ?_⟩
  calc ‖α f + β f‖ ≤ ‖α f‖ + ‖β f‖ := norm_add_le _ _
    _ ≤ 2 * Real.sqrt ℓ := by linarith
