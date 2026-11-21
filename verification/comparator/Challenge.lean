import Mathlib

/-- The Riemann hypothesis, Mathlib's own proposition `RiemannHypothesis`
(Mathlib.NumberTheory.LSeries.RiemannZeta). This is, verbatim, the type of the root
`RH.riemann_hypothesis` in `Theorems/Thm_RH_riemann_hypothesis.lean`.
Trusted file: imports only Mathlib; the proof is deliberately `sorry` (comparator's challenge/solution protocol). -/
theorem RH_for_comparator : RiemannHypothesis :=
  sorry

/-- GRH for Dirichlet `L`-functions right of the critical line: for every modulus `N` and every Dirichlet character `χ`
mod `N`, `L(χ, s) ≠ 0` when `Re s > 1/2`, except the pole of the trivial character at `s = 1`. Mathlib's
`DirichletCharacter.LFunction`; the body of `DirichletLNonvanishingRightOfHalf` in the alpo.ge tree's `Statements.lean`,
inlined so that only Mathlib constants appear. Proof deliberately `sorry`. -/
theorem GRH_for_comparator : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  sorry

/-- GRH on the critical strip: every zero of `L(χ, s)` with `0 < Re s < 1`, for every Dirichlet character `χ`, has
`Re s = 1/2`. The body of the alpo.ge tree's `DirichletLZerosOnLine`, inlined. Proof deliberately `sorry`. -/
theorem GRH_zeros_for_comparator : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
  sorry

/-- GRH on the critical strip for primitive characters: the same as `GRH_zeros_for_comparator`, restricted to
`χ.IsPrimitive`. The body of the alpo.ge tree's `PrimitiveDirichletLZerosOnLine`, inlined. Proof deliberately `sorry`. -/
theorem GRH_primitive_zeros_for_comparator : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
  sorry

/-- The deep Riemann hypothesis for Dirichlet `L`-functions, in its convergence form: for every non-principal Dirichlet
character `χ` and every real `t`, the partial Euler products `∏_{p ≤ x} (1 − χ(p) p^{−(1/2 + it)})⁻¹` converge as `x → ∞`.
(Conrad, "Partial Euler products on the critical line", 2005: convergence at one point of the critical line already gives
GRH for `L(s, χ)`; Kuo–Koyama state the conjecture with its limit and rate, which this form does not fix.) Only Mathlib
constants appear. Proof deliberately `sorry`. -/
theorem DRH_for_comparator : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ t : ℝ,
    ∃ L : ℂ, Filter.Tendsto (fun x : ℕ => ∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
      (1 - χ (p : ZMod N) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹) Filter.atTop (nhds L) :=
  sorry
