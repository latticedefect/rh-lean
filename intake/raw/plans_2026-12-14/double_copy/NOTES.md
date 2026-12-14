# double_copy: the double copy doubles the rapidity; gravity is `T_{q²} − q` (2026-12-14)

Tom, 2026-12-14: "Put it all in" (item 6 of the thesis_final list).

The Lean is in the tree: `Vendor/Whole/Dec14/DoubleCopy/DoubleCopy.lean`, module `Vendor.Whole.Dec14.DoubleCopy.DoubleCopy`,
namespace `RH.DoubleCopy`, imported by `Vendor.lean`; on `RH.BoostRotation`. `Axioms.lean` here prints the axioms of its 12
theorems into `axioms.out`: all `[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Source

new-physics `thesis_final` Chapter 12 §12.1.3, line 339: the gravitational impulse is the electromagnetic one with the
rapidity doubled (Arkani-Hamed, Huang, O'Connell; cited, not checked here). The match to depth 107 there is open
(`open:one-or-two-factors-of-two`) and not used.

## What it says

`gravity q λ = λ² − 2q`.

| Theorem | Statement |
|---|---|
| `doubled_rapidity`, `doubled_character` | `(2 cosh η)² − 2 = 2 cosh 2η`; in characters `χ₁² − 2χ₀ = χ₂ − χ₀` |
| `gravity_eq_hecke` | `λ² − 2q = T_{q²} − q` on an eigenvector (`heckePow q λ 2 − q`) |
| `gravity_vacuum`, `gravity_vacuum_square` | on the vacuum: `q² + 1 = 2q cosh 2η = 2√(q²) cosh(rapidity q²)`, the vacuum of degree `q²` |
| `gravity_matter` | on matter `λ = 2√q cos θ`: `2q cos 2θ` |
| `gravity_decay`, `sech_two_rapidity`, `gravity_decay_le` | decay per step `cos 2θ / cosh 2η`, at most `sech 2η = 2q/(q² + 1)` |
| `gravity_decays_faster` | `2q/(q² + 1) < 2√q/(q + 1)` for `q > 1`: gravity decays faster than electromagnetism |
| `gravity_gap`, `gravity_gap_ge` | gravity's gap `2q(cosh 2η − cos 2θ) ≥ (q − 1)²`, the gap floor of degree `q²` |

Reading: gravity at `p` is electromagnetism at `p²`, one rung up the rapidity ladder (`rapidity_pow`).
