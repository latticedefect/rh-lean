import Mathlib.Data.Real.Sqrt
import Mathlib.Data.PNat.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# The E-map and its dilation intertwining identity

Work order C4 (`CARVE_NEW_PROOF.md`), feeding the Invariance Proposition
(`../proof.md`, "The Invariance Proposition" section, step 2): the closed span
`V` of the E-map range is invariant under every dilation because the E-map
*exactly* intertwines dilation by `λ` on the source side with dilation by `λ`
on the target side, up to the scalar factor `(√λ)⁻¹`.

## The E-map

For `f : ℝ → ℂ` and `u : ℝ`, Riemann's map is

  `E f u := √u • ∑' n : ℕ+, f (n * u)`,

i.e. `√u · Σ_{n ≥ 1} f(nu)`. We index the sum over `n : ℕ+` (the positive
naturals) rather than `n : ℕ` so that the sum is literally `Σ_{n≥1}`, matching
Riemann's `θ`-type sum with no `n = 0` term to exclude. The scalar `√u` acts on
the complex-valued sum via the standard `ℝ`-module structure on `ℂ`.

This is exactly the object measured (to `2e-26`) in
`sage/79_dilation_intertwining_close.sage`, whose docstring records:
`E(f)(u) = u^{1/2} * sum_{n>=1} f(n*u)` and the intertwining identity
`E(f(q.))(u) = q^{-1/2} * E(f)(qu)` for prime scalings `q`. The theorem below
is the same identity for *every* `λ > 0`, not just primes — the ledger's
"algebraic, no convergence hypotheses" remark (`proof.md`, Invariance
Proposition, step 2) is literal: the identity is termwise index relabelling
(`n ↦ n`, same index set, same terms up to reassociating the product inside
`f`'s argument) composed with pure `√`-algebra, so it holds for the `tsum`
regardless of whether the underlying series converges.

## Contents

* `E` — the map itself.
* `E_map_dilation` — the exact intertwining identity, for every `0 < λ`.
* `E_map_dilation_prime` — the corollary for `λ = (q : ℝ)` a prime (or any
  `1 < q`), matching the sage script's headline case.
* `E_map_smul` — linearity of `E` in `f` under scalar multiplication (bonus,
  also unconditional: `Mathlib`'s `tsum_const_smul''` needs no summability
  hypothesis for scalars in a `DivisionSemiring`, which is exactly the `ℝ`
  case here).
-/

namespace ClassicalRH.Confluence

open scoped BigOperators

/-- Riemann's map: `E f u = √u · Σ_{n ≥ 1} f(n u)`, valued in `ℂ`.
The sum is a `tsum` over the positive naturals `ℕ+`, so it is defined (as `0`)
even when the series does not converge — the dilation identity below holds
regardless. -/
noncomputable def E (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  Real.sqrt u • ∑' n : ℕ+, f ((n : ℝ) * u)

/-- The exact dilation intertwining identity: for every `λ > 0` and every
`u : ℝ`,

  `E (f ∘ (λ ·)) u = (√λ)⁻¹ • E f (λ u)`.

Proof is pure algebra: relabel the summand `f (λ * (n * u))` as
`f (n * (λ * u))` (same index `n`, same real number inside `f`, by `ring`),
then reduce the surviving scalar identity `√u = (√λ)⁻¹ * √(λ u)` to
`Real.sqrt_mul` and cancellation. No summability/convergence hypothesis is
used or needed. -/
theorem E_map_dilation (f : ℝ → ℂ) {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    E (fun y => f (lam * y)) u = (Real.sqrt lam)⁻¹ • E f (lam * u) := by
  have hsum : (∑' n : ℕ+, f (lam * ((n : ℝ) * u))) = ∑' n : ℕ+, f ((n : ℝ) * (lam * u)) :=
    tsum_congr fun n => congrArg f (by ring)
  have hsqrt : Real.sqrt u = (Real.sqrt lam)⁻¹ * Real.sqrt (lam * u) := by
    rw [Real.sqrt_mul hlam.le u, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hlam).ne']
  show Real.sqrt u • (∑' n : ℕ+, f (lam * ((n : ℝ) * u)))
      = (Real.sqrt lam)⁻¹ • (Real.sqrt (lam * u) • ∑' n : ℕ+, f ((n : ℝ) * (lam * u)))
  rw [hsum, smul_smul, ← hsqrt]

/-- Specialization of `E_map_dilation` to `λ = (q : ℝ)` for a natural `q > 1`
(in particular any prime `q`), matching the case measured in
`sage/79_dilation_intertwining_close.sage`. -/
theorem E_map_dilation_prime (f : ℝ → ℂ) {q : ℕ} (hq : 1 < q) (u : ℝ) :
    E (fun y => f ((q : ℝ) * y)) u = (Real.sqrt (q : ℝ))⁻¹ • E f ((q : ℝ) * u) :=
  E_map_dilation f (by exact_mod_cast Nat.zero_lt_of_lt hq) u

/-- Bonus: `E` is `ℝ`-linear in `f` under scalar multiplication. Unconditional
(no summability hypothesis) since `Mathlib`'s `tsum_const_smul''` handles the
scalar-zero case internally for scalars in a `DivisionSemiring` (here `ℝ`). -/
theorem E_map_smul (f : ℝ → ℂ) (c : ℝ) (u : ℝ) :
    E (fun y => c • f y) u = c • E f u := by
  show Real.sqrt u • (∑' n : ℕ+, c • f ((n : ℝ) * u)) = c • (Real.sqrt u • ∑' n : ℕ+, f ((n : ℝ) * u))
  rw [tsum_const_smul'' c, smul_smul, mul_comm, ← smul_smul]

end ClassicalRH.Confluence
