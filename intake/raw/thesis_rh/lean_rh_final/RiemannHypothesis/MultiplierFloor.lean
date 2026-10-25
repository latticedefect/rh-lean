import RiemannHypothesis.Collapse
import RiemannHypothesis.CombFloor

/-!
# Probe: the multiplier's negative region is τ-bounded (step-2 opener)

Two lemmas in `RiemannHypothesis.Collapse`, standing on:
  * `dirichletKernel`, `collapsedMultiplier` (Collapse.lean, exact defs)
  * `RiemannHypothesis.CombFloor.sum_vonMangoldt_div_sqrt_le`
      (Σ_{Icc 1 ⌊x⌋₊} Λ n/√n ≤ 2(log 4+4)√x)
  * `RiemannHypothesis.ArchKernel.archKernel_tendsto_atTop`
      (Tendsto archKernel atTop atTop)

No normalization adaptation needed: dirichletKernel is the finite comb
Σ_{n∈range(⌊x⌋₊+1), 2≤n} Λ(n)·n^(-1/2)·cos(τ·log n), so |cos|≤1 + triangle
+ index-align (range→Icc, Λ(0)=Λ(1)=0) lands exactly on the CombFloor bound.
-/

namespace RiemannHypothesis.Collapse

open MeasureTheory

/-- **Lemma 1** — the Dirichlet comb is bounded by the Chebyshev weight column,
uniformly in `τ`: `|D_x(τ)| ≤ 2·(log 4 + 4)·√x`. Triangle inequality
(`|cos| ≤ 1`, and `Λ(n)·n^{-1/2} ≥ 0`) collapses the comb onto its absolute
weights, which the index alignment identifies with `Σ_{n≤⌊x⌋} Λ(n)/√n`. -/
lemma dirichletKernel_abs_le (x : ℝ) (hx : 1 ≤ x) (τ : ℝ) :
    |dirichletKernel x τ| ≤ 2 * (Real.log 4 + 4) * Real.sqrt x := by
  -- triangle inequality + |cos| ≤ 1
  have hbound : |dirichletKernel x τ| ≤ ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
      (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2) else 0) := by
    rw [dirichletKernel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    by_cases h2 : 2 ≤ n
    · simp only [if_pos h2]
      have hc : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2) :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      rw [abs_mul, abs_of_nonneg hc]
      exact mul_le_of_le_one_right hc (Real.abs_cos_le_one _)
    · simp [if_neg h2]
  -- index alignment: range(⌊x⌋₊+1) with `if 2 ≤ n` = Icc 1 ⌊x⌋₊ of Λ n / √n
  have hsubset : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.range (⌊x⌋₊ + 1) := by
    intro n hn
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.mem_Icc.mp hn).2
  have hzero : ∀ n ∈ Finset.range (⌊x⌋₊ + 1), n ∉ Finset.Icc 1 ⌊x⌋₊ →
      (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2) else 0) = 0 := by
    intro n hn hn'
    have hnm : n ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn'
    have hn0 : n = 0 := by omega
    subst hn0
    simp
  have heq : (∑ n ∈ Finset.range (⌊x⌋₊ + 1),
      (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2) else 0))
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) := by
    rw [← Finset.sum_subset hsubset hzero]
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2]
      have hrp : (n : ℝ) ^ (-(1 : ℝ)/2) = (Real.sqrt (n : ℝ))⁻¹ := by
        rw [neg_div, Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
      rw [hrp, div_eq_mul_inv]
    · have h1 : n = 1 := by
        have := (Finset.mem_Icc.mp hn).1
        omega
      subst h1
      rw [if_neg h2]
      simp [ArithmeticFunction.vonMangoldt_apply_one]
  rw [heq] at hbound
  exact hbound.trans (RiemannHypothesis.CombFloor.sum_vonMangoldt_div_sqrt_le x hx)

/-- **Lemma 2** — the multiplier is positive past a threshold in `τ`: the
negative region of `m_x` is confined to a bounded `τ`-interval, at every level.
From `archKernel_tendsto_atTop` (it exceeds `2·(the lemma-1 bound)` eventually)
plus the uniform comb bound. -/
lemma collapsedMultiplier_pos_far (x : ℝ) (hx : 1 ≤ x) :
    ∃ T : ℝ, ∀ τ : ℝ, T ≤ τ → 0 < collapsedMultiplier x τ := by
  set B := 2 * (Real.log 4 + 4) * Real.sqrt x with hB
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (RiemannHypothesis.ArchKernel.archKernel_tendsto_atTop.eventually_gt_atTop (2 * B))
  refine ⟨T, fun τ hτ => ?_⟩
  have hgt : 2 * B < archKernel τ := hT τ hτ
  have habs : |dirichletKernel x τ| ≤ B := dirichletKernel_abs_le x hx τ
  have hle : dirichletKernel x τ ≤ B := (le_abs_self _).trans habs
  simp only [collapsedMultiplier]
  linarith

end RiemannHypothesis.Collapse
