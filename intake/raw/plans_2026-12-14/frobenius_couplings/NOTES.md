# frobenius_couplings: Frobenius traces as couplings, a gap at several primes at once (2026-12-14)

Tom, 2026-12-14: "Put it all in" (item 4 of the thesis_final list).

The Lean is in the tree: `Vendor/Whole/Dec14/FrobeniusCouplings/FrobeniusCouplings.lean`, module
`Vendor.Whole.Dec14.FrobeniusCouplings.FrobeniusCouplings`, namespace `RH.FrobeniusCouplings`, imported by `Vendor.lean`; on
`RH.BoostRotation`. `Axioms.lean` here prints the axioms of its 5 theorems into `axioms.out`: all
`[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Source

new-physics `thesis_final` Chapter 9 §9.3.7, lines 899–919: the form `I − Σ_q z_q T_q`, its critical surface
`Σ z_q (q + 1) = 1`, and each cusp mode seeing `1 − Σ z_q a_f(q)`. The thesis's quartic coefficients and its first-order
claim come from rules it chose and are not used here.

## What it says

Over any finite set of primes `S` with degrees `q > 0` and couplings `z ≥ 0`:

| Theorem | Statement |
|---|---|
| `surface_identity` | on the surface, `1 − Σ z_q a_q = Σ z_q (q + 1 − a_q)` |
| `multi_prime_gap` | under Ramanujan `a_q ≤ 2√q`: `1 − Σ z_q a_q ≥ Σ z_q (√q − 1)²` |
| `multi_prime_gap_pos` | positive once one prime with `q ≠ 1` has `z_q > 0` |
| `multi_prime_gap_boost` | for `a_q = 2√q cos θ_q`: the gap is `Σ z_q 2√q (cosh η_q − cos θ_q)` |
| `uniform_over_forms` | one bound for every form satisfying Ramanujan: it depends only on `z` and `q` |

On the shtuka every gluing eigensystem satisfies Ramanujan at rank 8 (proved) and at rank 16 through `DeligneDelta`, so the
bound applies there.
