# abc_effective: an explicit constant for Szpiro on the Frey modification

Tom, 2026-12-15: "why aren't we doing that" (go-ahead), for porting OpenAI's effective abc (`../abc_effective_port/`) and
putting its explicit constant on the tree's Szpiro bound for the Frey modification.

Module: `Vendor/Whole/Dec14/AbcEffective/AbcEffective.lean`, namespace `RH.AbcEffective`, 30 theorems. It imports
`Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka`, `OAI.NumberTheory.ABC.Effective.Main` and
`OAI.NumberTheory.ABC.Effective.OptimalMultiplier` (for `ratio_seed`). Pin: rh-lean's (Lean v4.33.1, Mathlib
`0df444a`). `lake env lean` clean with no warnings; `lake build Vendor.Whole.Dec14.AbcEffective.AbcEffective`
completed successfully. `Axioms.lean` here prints the axioms of all 30 into `axioms.out`: every one is
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `axiom`, `native_decide`, `decide` or `#eval`;
`scripts/forbidden-scan.sh`: clean. Not imported by `Vendor.lean` (a shared file; the parent session wires it). No
receipt: a bridge between statements; the size of the constant was computed in the session scratchpad (below).

## Sources

- OpenAI, openai/math @d8a83e95, `lean/OAI/NumberTheory/ABC/Effective/Main.lean`: `log_radical_bound` (L24),
  `explicit_abc_bound` (L56), `strict_cutoff` (L62), `optimal_multiplier` (L68), `primrec_maximizers` (L75),
  `primrec_optimum` (L86) (line numbers of the upstream file; the port file is byte-identical); `Effective/Statement.lean`
  (the constants, L29–L41); `Effective/OptimalMultiplier.lean`
  (`ratio_seed`, L78). Their comparator statements: `lean/ComparatorChallenges/EffectiveABC.lean` L59–L103, listed in
  `lean/docs/383.md`.
- The tree's ineffective derivation, which this follows: `RH.FreyStitch.freyDiscSzpiro`
  (`Vendor/Whole/Dec14/FreyStitch/FreyStitch.lean:164`, `|Δ| = 16 (ABC)² ≤ 16 C⁶`), `RH.FreyStitch.freySzpiro_of_conjecture`
  (`|c₄|³ ≤ 4096 C⁶`), and `RH.AbsoluteShtuka.frey_szpiro_legs` (`Vendor/Whole/Dec14/AbsoluteShtuka/AbsoluteShtuka.lean`,
  `freyMod`, `freyMod_degChange`, `log_radical`, `legWeight_eq_logarithmicRadical`).

## The constant

`K_δ = cutoff δ = 3 ^ heightThreshold η`, `η = δ/(1 + 2δ)`, `heightThreshold η = 2 ^ (digitCount η)³`,
`digitCount η = 2 ^ (wittLength η)⁵⁰`, `wittLength η = 2 ^ ⌈64000/η⌉₊`. The same number is OpenAI's valid multiplier
and the cutoff of their search.

## Theorems

| Theorem | Statement |
|---|---|
| `explicit_abc` | `C ≤ cutoff δ · rad(ABC)^{1+δ}` for coprime positive `A + B = C` (OpenAI's `explicit_abc_bound`) |
| `cutoff_mem`, `optimum_mem` | `cutoff δ` and `optimum δ` are valid abc multipliers |
| `optimum_isLeast` | `optimum δ` is the least valid multiplier (OpenAI's `optimal_multiplier`) |
| `optimum_pos_le_cutoff`, `cutoff_pos` | `0 < optimum δ ≤ cutoff δ`; `0 < cutoff δ` |
| `freyDisc_pos`, `freyDisc_le_sixth` | `0 < |Δ(E_{A,B})|`; `|Δ| = 16 (ABC)² ≤ 16 C⁶` |
| `freyDisc_le_of_mem` | for any valid multiplier `K`: `|Δ| ≤ 16 K⁶ rad(ABC)^{6+6δ}` |
| `freyDisc_explicit` | `|Δ| ≤ 16 · cutoff(δ)⁶ · rad(ABC)^{6+6δ}`: `freyDiscSzpiro` with its `K` explicit |
| `freySzpiro_explicit`, `freySzpiro_effective` | `|c₄|³ ≤ 4096 · cutoff(ε/6)⁶ · rad(ABC)^{6+ε}`; the tree's `FreySzpiro` with that witness |
| `frey_legs_of_mem` | for any valid multiplier `K > 0`: `degChange(freyMod) ≤ (6 + 6δ) Σ_legs log p + log (16 K⁶)` |
| `frey_szpiro_legs_explicit` | **`degChange ≤ (6 + 6δ) Σ_legs log p + log (16 · cutoff(δ)⁶)`** |
| `frey_szpiro_legs_explicit'` | the `(6 + ε)` form: `degChange ≤ (6 + ε) Σ_legs log p + log (16 · cutoff(ε/6)⁶)` |
| `frey_szpiro_legs_effective` | `frey_szpiro_legs` with `K = 16 · cutoff(ε/6)⁶` named: `∃ K, 0 < K ∧ K = 16 · cutoff(ε/6)⁶ ∧ …` |
| `frey_szpiro_legs_optimum` | the same with the least multiplier: `+ log (16 · optimum(δ)⁶)` |
| `log_lt_legs_of_cutoff_le` | for `C ≥ cutoff δ`: `log C < (1 + δ) Σ_legs log p − δ log 2` (OpenAI's `strict_cutoff` with `ratio_seed`) |
| `frey_legs_beyond_cutoff` | for `C ≥ cutoff δ`: `degChange < (6 + 6δ) Σ_legs log p + (4 − 6δ) log 2`, i.e. constant `16 · 2^{−6δ}` |
| `legWeight_gt` | for `0 < η < 1/2`, `log C ≥ heightThreshold η`: `(1 − η) log C < Σ_legs log p` (OpenAI's `log_radical_bound`) |
| `logarithmicRadical_gt` | the same with Alpöge's `logarithmicRadical (A/C)` |
| `optimum_attained` | some coprime positive `A + B = C`, `C < cutoff δ`, has `C = optimum δ · rad(ABC)^{1+δ}` |
| `maximizers_primrec` | OpenAI's `primrec_maximizers`, restated |
| `frey_constant_primrec` | a primitive recursive `power` with `(16 · optimum(p/q)⁶)^q = 16^q (v₁/v₂)⁶`, `v = power p q` |
| `eta_one`, `ceil_third`, `cutoff_one_shape` | `η(1) = 1/3`; `⌈64000 · 3⌉₊ = 192000`; `cutoff 1 = 3 ^ 2 ^ (2 ^ (2 ^ 192000) ^ 50) ^ 3` |
| `cutoff_one` | **`cutoff 1 = 3 ^ 2 ^ 2 ^ (3 · 2 ^ 9600000)`** |
| `frey_szpiro_legs_one` | `degChange ≤ 12 Σ_legs log p + log (16 · (3 ^ 2 ^ 2 ^ (3 · 2 ^ 9600000))⁶)` |
| `effective_szpiro_on_shtuka` | capstone: the explicit leg form, beyond the cutoff, `0 < optimum ≤ cutoff` attained below it, the Frey constant computable |

## What is proved, and what is cited

- Proved here: everything in the table, from OpenAI's theorems and the tree's Frey objects. The derivation is the
  tree's: `|Δ| = 16 (ABC)² ≤ 16 C⁶`, and `C ≤ K rad^{1+δ}` to the sixth power. The constant `16 K⁶` and the exponent
  `6 + 6δ` are exactly what that route gives; nothing sharper is claimed.
- Used from the port (OpenAI's proofs, compiled here, standard axioms): `explicit_abc_bound`, `strict_cutoff`,
  `optimal_multiplier`, `log_radical_bound`, `primrec_maximizers`, `primrec_optimum`, `ratio_seed`.
- The radical stands in for the conductor, as in `RH.FreyStitch`: this is Szpiro for the Frey discriminant against
  `rad(ABC)`, not against the conductor of a minimal model.
- `optimum δ` is the least multiplier for abc, not for the Frey inequality: `16 C⁶` loses against `16 (ABC)²`, so a
  smaller Szpiro constant than `16 · optimum(δ)⁶` may hold; it is not claimed and not ruled out.

## Computing the constant

`CutoffOne.lean` in this folder (output `CutoffOne.out`; until 2026-12-17 only in a session scratchpad) proves
`cutoff 1 = 3 ^ 2 ^ 2 ^ (3 · 2 ^ 9600000)` and, for the `(6 + ε)` form at `ε = 1`,
`cutoff (1/6) = 3 ^ 2 ^ 2 ^ (3 · 2 ^ 25600000)`; `#eval` checked the algorithm's first exponent
`(64000 (q + 2p) + p − 1)/p` = 192000 at `p = q = 1` and 512000 at `p = 1, q = 6`.

The number cannot be evaluated or written down. `K₁ = 3 ^ 2 ^ 2 ^ N` with `N = 3 · 2^9600000`, itself a 2,889,889-digit
integer; `log₁₀ log₁₀ log₁₀ log₁₀ K₁ ≈ 2,889,887.914`. Lean's kernel refuses `Nat.pow` with an exponent beyond 32 bits,
so `cutoff_one` is proved by congruences between syntactically equal terms (`pow_mul` with Mathlib's `Monoid` instance,
the same instance as the definitions), never by evaluation. OpenAI's `threshold 1 1` computes the same number by the
same formula; it is primitive recursive but cannot be run. The least multiplier `optimum 1` is computable in principle
(`primrec_optimum`), by a search over all triples with `c` below this cutoff; that search cannot be run either.

## Not done here

- No smaller explicit constant: their proof gives only `cutoff δ`. The optimum is defined and computable in principle,
  but its value was not computed and no bound on it below `cutoff δ` is known here.
- The conductor version of Szpiro (minimal model, `N_E` in place of `rad(ABC)`) is not stated.

In the tree since 2026-12-17: `Vendor.Whole.Dec14.AbcEffective.CutoffSixth` has `threshold_e`, `eta_sixth`, `ceil_eighth`
and `cutoff_sixth` (`cutoff (1/6) = 3 ^ 2 ^ 2 ^ (3 · 2 ^ 25600000)`), on the standard axioms (`axiomsCutoffSixth.out`;
`threshold_e` on `propext` alone). `scratch/digits.py` computes the digit counts quoted above.
