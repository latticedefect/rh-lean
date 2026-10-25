import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries

/-!
# `DressingIdentity` — the BBM difference operator, classically (C7-adjacent)

Framework reading (ledger, script 85, exact at `6e-25`): the dressing identity
`Δψ_z = x^{−z}` is the statement that the BBM difference operator carries the Hurwitz
eigenfunction to the pure Mellin character; its boundary value `ψ_z(0) = −ζ(z)` is the
`x = 0` limit that plants the Riemann zeta itself at the base of the eigenfunction family.
This file formalizes the *classical* (pre-completion, Dirichlet-series) form of that
identity, `ζ(z, x) − ζ(z, x+1) = x^{−z}`, obtained by telescoping the defining sum
`ζ(z, x) = Σ_{n≥0} (x+n)^{−z}`.

## Why this lives at the series level, not the `hurwitzZeta`-function level

Mathlib's `HurwitzZeta.hurwitzZeta` is parametrized by `a : UnitAddCircle`, i.e. `ℝ ⧸ ℤ`. On
that quotient, `a` and `a + 1` are the *same point* — `AddCircle.coe_add_period (1 : ℝ) x :
(↑(x + 1) : UnitAddCircle) = ↑x` — so `hurwitzZeta (↑(x+1)) s = hurwitzZeta (↑x) s`
*trivially*, by periodicity, with no content. Below (`hurwitzZeta_coe_add_one`) that trivial
fact is recorded and proved in two lines. It is emphatically **not** the dressing identity:
the dressing identity says the *shifted Dirichlet series* differs from the unshifted one by
`x^{-z}`, which is a nonzero difference for every `x > 0` and every `s` with `1 < re s` (the
`x^{-z}` term does not vanish). If one naively tried to state the dressing identity as
`hurwitzZeta (↑(x+1)) s - hurwitzZeta (↑x) s = x^{-s}`, periodicity would force the left side
to be identically `0`, contradicting the right side — the UnitAddCircle parametrization
*collapses exactly the content the classical identity carries*. The honest home for the
identity is therefore the Dirichlet series (`tsum`) itself: `dressing_identity` below, stated
for a free real shift `x > 0`, with no periodicity applied. `dressing_identity_hurwitzZeta`
then reconnects this to Mathlib's actual `hurwitzZeta` function on the domain
(`x ∈ (0, 1]`) where the *unshifted* series `Σ' n, (x+n)^{-s}` literally computes
`hurwitzZeta x s` (`HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re`), making visible in Lean that
`hurwitzZeta x s` and the shifted tail sum differ by precisely `x^{-s}`, not by `0`.

## Contents

* `dressing_identity` — the classical telescoping identity, purely at the level of the
  defining Dirichlet series: for `1 < s.re` and `x > 0`,
  `(∑' n : ℕ, 1/(x+n)^s) - (∑' n : ℕ, 1/(x+1+n)^s) = 1/x^s`.
* `dressing_identity_hurwitzZeta` — the same identity with the *first* sum identified with
  Mathlib's `HurwitzZeta.hurwitzZeta` on `x ∈ (0, 1]`, where `hasSum_hurwitzZeta_of_one_lt_re`
  applies.
* `hurwitzZeta_coe_add_one` — the trivial periodicity fact on `UnitAddCircle`, recorded to
  make the "why not at the function level" argument above precise and checked.
* `boundary_value` — the `x = 1` case: the tail sum `∑' n : ℕ, 1/(n+1)^s` *is* `riemannZeta s`
  for `1 < s.re` (re-exporting Mathlib's `zeta_eq_tsum_one_div_nat_add_one_cpow`), the base
  case of the eigenfunction family the ledger calls `ψ_z(0)`.

## Source pointers

- `Mathlib.NumberTheory.LSeries.HurwitzZeta` — `hurwitzZeta`,
  `hasSum_hurwitzZeta_of_one_lt_re`.
- `Mathlib.NumberTheory.LSeries.RiemannZeta` — `riemannZeta`,
  `zeta_eq_tsum_one_div_nat_add_one_cpow`.
- `Mathlib.Analysis.PSeries` — `Real.summable_one_div_nat_add_rpow`.
- `Mathlib.Analysis.SpecialFunctions.Pow.Real` — `Complex.norm_cpow_eq_rpow_re_of_pos`.
- `Mathlib.Topology.Algebra.InfiniteSum.NatInt` — `Summable.tsum_eq_zero_add`.
- `../proof.md`, "THE MEMBERSHIP CLOSES CLASSICALLY" (2026-07-01) and script 85 of
  `Riemann Hypothesis as Vacuum Stability -- The Confluence on B2(167).md` — the informal
  statement this file formalizes.
-/

namespace ClassicalRH.Confluence.DressingIdentity

open HurwitzZeta Complex

/-! ## 0. Summability of the shifted Dirichlet series

Termwise norm comparison with `Real.summable_one_div_nat_add_rpow` (unrestricted real shift),
via `Complex.norm_cpow_eq_rpow_re_of_pos` at the strictly positive base `x + n`. -/

/-- **The shifted Dirichlet series is summable** for `1 < s.re`, any real shift `x > 0`. This is
the complex, positive-shift analogue of `Complex.summable_one_div_nat_cpow`; it underlies both
`dressing_identity` and its `hurwitzZeta` corollary. -/
theorem summable_shifted {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => (1 : ℂ) / ((x : ℂ) + n) ^ s) := by
  rw [← summable_norm_iff]
  have heq : ∀ n : ℕ, ‖(1 : ℂ) / ((x : ℂ) + n) ^ s‖ = 1 / |(n : ℝ) + x| ^ s.re := by
    intro n
    have hxn : (0 : ℝ) < (n : ℝ) + x := by positivity
    rw [norm_div, norm_one, show (x : ℂ) + (n : ℂ) = (((n : ℝ) + x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hxn, abs_of_pos hxn]
  simp only [heq]
  exact (Real.summable_one_div_nat_add_rpow x s.re).mpr hs

/-! ## 1. The dressing identity, at the level of the defining Dirichlet series -/

/-- **The dressing identity** (`Δψ_z = x^{−z}`, ledger script 85, exact at `6e-25`): telescoping
the defining sum `ζ(z, x) = Σ_{n≥0} (x+n)^{−z}` against its unit shift `ζ(z, x+1)` peels off
exactly the `n = 0` term `x^{−z}`. Proved by `Summable.tsum_eq_zero_add` reindexing the first
series against the second. -/
theorem dressing_identity {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, (1 : ℂ) / ((x : ℂ) + n) ^ s) - (∑' n : ℕ, (1 : ℂ) / ((x : ℂ) + 1 + n) ^ s)
      = 1 / (x : ℂ) ^ s := by
  have hstep := (summable_shifted hx hs).tsum_eq_zero_add
  have h0 : (x : ℂ) + ((0 : ℕ) : ℂ) = (x : ℂ) := by push_cast; ring
  have hshift : (fun n : ℕ => (1 : ℂ) / ((x : ℂ) + (((n : ℕ) + 1 : ℕ) : ℂ)) ^ s)
      = fun n : ℕ => (1 : ℂ) / ((x : ℂ) + 1 + n) ^ s := by
    funext n
    have hbase : (x : ℂ) + (((n : ℕ) + 1 : ℕ) : ℂ) = (x : ℂ) + 1 + n := by push_cast; ring
    rw [hbase]
  rw [h0, hshift] at hstep
  rw [hstep]
  ring

/-! ## 2. Reconnecting to Mathlib's `hurwitzZeta`, on the domain where it agrees with the
unshifted series -/

/-- **The dressing identity, with the unshifted series identified as `hurwitzZeta`.** For
`x ∈ (0, 1]` — the domain of `HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re` intersected with
`x > 0` — the first sum of `dressing_identity` *is* `HurwitzZeta.hurwitzZeta x s`. This makes
the "series, not function" point of the module docstring concrete: `hurwitzZeta x s` and the
shifted tail sum differ by exactly `1/x^s`, not by `0` as the trivial periodicity
(`hurwitzZeta_coe_add_one`) would suggest if misapplied at the function level. -/
theorem dressing_identity_hurwitzZeta {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {s : ℂ}
    (hs : 1 < s.re) :
    hurwitzZeta (x : UnitAddCircle) s - (∑' n : ℕ, (1 : ℂ) / ((x : ℂ) + 1 + n) ^ s)
      = 1 / (x : ℂ) ^ s := by
  have hcomm : hurwitzZeta (x : UnitAddCircle) s = ∑' n : ℕ, (1 : ℂ) / ((x : ℂ) + n) ^ s := by
    rw [← (hasSum_hurwitzZeta_of_one_lt_re ⟨hx0.le, hx1⟩ hs).tsum_eq]
    exact tsum_congr fun n => by rw [add_comm]
  rw [hcomm]
  exact dressing_identity hx0 hs

/-- **The trivial periodicity of `hurwitzZeta` on `UnitAddCircle`.** Re-derived from
`AddCircle.coe_add_period`: since `a` and `a + 1` are the *same point* of `ℝ ⧸ ℤ`,
`hurwitzZeta` (built on `UnitAddCircle`) does not see the unit shift at all. Contrast with
`dressing_identity_hurwitzZeta`, where the *series* representative does see it, by exactly
`1/x^s`. -/
theorem hurwitzZeta_coe_add_one (x : ℝ) (s : ℂ) :
    hurwitzZeta ((x + 1 : ℝ) : UnitAddCircle) s = hurwitzZeta (x : UnitAddCircle) s := by
  rw [AddCircle.coe_add_period (1 : ℝ) x]

/-! ## 3. Boundary value: the `x = 1` tail sum is the Riemann zeta itself -/

/-- **Boundary value** (`ψ_z(0)` in the ledger's indexing of the eigenfunction family): the tail
sum `Σ_{n≥1} n^{−s}`, written here in the `n + 1` form to avoid `0^s`, *is* `riemannZeta s` for
`1 < s.re`. Re-export of `zeta_eq_tsum_one_div_nat_add_one_cpow`. -/
theorem boundary_value {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s) = riemannZeta s :=
  (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm

end ClassicalRH.Confluence.DressingIdentity
