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

/-- The deep Riemann hypothesis for Dirichlet `L`-functions: for every non-principal Dirichlet character `χ` and every real
`t`, the partial Euler products `∏_{p ≤ x} (1 − χ(p) p^{−(1/2 + it)})⁻¹` converge as `x → ∞`, to a nonzero limit wherever
`L(1/2 + it, χ) ≠ 0`. (Conrad, "Partial Euler products on the critical line", 2005: the limit is then `L(1/2 + it, χ)`, times
`√2` at `t = 0` for real `χ`, and convergence to a nonzero limit at one point of the line gives GRH for `L(s, χ)`; Kuo–Koyama
also fix the rate.) Only Mathlib constants appear. Proof deliberately `sorry`. -/
theorem DRH_for_comparator : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ t : ℝ,
    ∃ L : ℂ, Filter.Tendsto (fun x : ℕ => ∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
      (1 - χ (p : ZMod N) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹) Filter.atTop (nhds L) ∧
      (DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 → L ≠ 0) :=
  sorry

open MeasureTheory in
/-- The deep Riemann hypothesis for `ζ` in the record's form: the pole-corrected partial Euler products
`∏_{p < N} (1 − p^{−s}) · exp(∫₁ᴺ t^{−s} (1 − 1/t)/log t dt)` converge locally uniformly on `Re s > 1/2`. The hypothesis of the
record's sealed `RH.DeepRH.zeta_pole_corrected_door`, which with `RH.riemann_hypothesis_of_zeta_ne_zero` gives
`RiemannHypothesis` (intake `RH.DRHDoors.riemannHypothesis_of_deepRHZeta`). Only Mathlib constants appear. Proof deliberately
`sorry`. -/
theorem DRH_zeta_for_comparator : ∃ g : ℂ → ℂ, TendstoLocallyUniformlyOn
    (fun (N : ℕ) (s : ℂ) => (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))) *
      Complex.exp (∫ t in Set.Ioc (1 : ℝ) N, (t : ℂ) ^ (-s) * (((1 - t⁻¹) / Real.log t : ℝ) : ℂ)))
    g Filter.atTop {s : ℂ | 1 / 2 < s.re} :=
  sorry
