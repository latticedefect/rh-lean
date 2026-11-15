# golden_door — doors for `plans_2026-11-08/golden_residue`

Tom 2026-11-15: "I feel like a lot of stuff has been left in intake and not used", "Yes, start wiring".

`GoldenDoor.lean` (`RH.GoldenResidue`, continuing `plans_2026-11-08/golden_residue/GoldenResidue.lean`, which it imports
with `plans_2026-11-15/one_sided_riesz/OneSidedZ.lean`): 13 theorems, compiled with `test.sh` (no errors, no warnings),
axioms `[propext, Classical.choice, Quot.sound]` (`GoldenDoor.out`). Intake only, nothing frozen.

## What it applies
- `RH.GoldenResidue.dedekindZeta_eq` (`ζ_K = ζ · L(·, χ₅)` right of `1`, `K = ℚ(√5)`) and `LFunction_chi5_one`
  (`L(1, χ₅) = 2 log φ / √5`), both applied by no door before.
- Sealed: `RH.Golden.GoldenRH`, `zeta_ne_zero_of_goldenRH`, `golden_ne_zero_of_one_le_re`, `RH.Collab.Mellin.zetaReg`
  (`differentiable_zetaReg`, `zetaReg_of_ne`, `zetaReg_one`), `RH.riemann_hypothesis_of_zeta_ne_zero`.
- Intake: `RH.OneSided.ne_zero_of_oneSided_general_Z`, `zetaReg_ne_zero_of_real`.

## Statements
| Theorem | Statement |
|---|---|
| `goldenReg`, `differentiable_goldenReg` | `goldenReg s = zetaReg s · L(s, χ₅)`, entire |
| `goldenReg_one`, `goldenReg_one_ne_zero` | `goldenReg 1 = 2 log φ / √5 ≠ 0` |
| `goldenReg_eq_dedekind` | `goldenReg s = (s − 1) ζ_K(s)` for `Re s > 1` |
| `goldenReg_unique` | a function holomorphic on `Re s > ½` equal to `(s − 1) ζ_K(s)` on `Re s > 1` is `goldenReg` there |
| `goldenRH_iff_goldenReg` | `GoldenRH` ⇔ `goldenReg` has no zero on `Re s > ½` |
| `goldenRH_iff_dedekind` | `GoldenRH` ⇔ some holomorphic continuation of `(s − 1) ζ_K(s)` to `Re s > ½` has no zero there |
| `riemannHypothesis_of_dedekindGolden` | door: such a continuation ⇒ RH |
| `goldenReg_ne_zero_of_real` | `L(t, χ₅) ≠ 0` on real `(½, 1)` ⇒ `goldenReg` nonzero at real points right of `½` |
| `goldenReg_ne_zero_of_oneSided` | the general one-sided door with `Z = goldenReg` |
| `riemannHypothesis_of_oneSided_golden` | door: `L(t, χ₅) ≠ 0` on real `(½, 1)` and, for every `ε`, a reader of `goldenReg` bounded on one side by `C x^ε` ⇒ RH |

## Open inputs, and what is not built
- `GoldenRH` itself (the sealed open statement `RH.Golden.goldenRH`): RH and GRH for `χ₅` together.
- In the one-sided door: `L(t, χ₅) ≠ 0` for real `½ < t < 1` (a hypothesis here; not proved in Lean), and the one-sided bound.
- Not built: a concrete reader. The natural one is the prime-ideal count of `ℚ(√5)`, `r(x) = (Σ_{n ≤ x} Λ(n)(1 + χ₅(n)) − x)/√x`,
  whose relation would be `s · goldenReg · ∫ = −goldenReg′ − goldenReg` (`D = s`, `N = 1`, `E = −1`); its Dirichlet series is
  `RH.KnotsPrimes.golden_logDeriv` (`plans_2026-11-08/knots_primes/`), applied by no door. The Mellin transform of the
  summatory function and the integrability facts are not written.
