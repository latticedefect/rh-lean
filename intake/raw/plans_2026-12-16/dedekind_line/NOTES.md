# dedekind_line: ζ_K ≠ 0 on re s ≥ 1, and Alpöge's ERH on the tree (2026-12-16)

The owner, 2026-12-16: "Lift the 62 files" (Levent Alpöge's `project-zeros`, the import cone of `P/M14008`, the Hecke
theta-method continuation of ζ_K), to complete Alpöge's form of the extended Riemann hypothesis in the tree.

**Change of plan before anything was lifted (the coordinating session):** the tree already has a continuation of ζ_K,
OpenAI's entire `g` with `g 1 ≠ 0` and `g = (s − 1) ζ_K` on `re s > 1` (`Ports/OpenaiErh`), and that is all the 3-4-1
argument on `re s = 1` needs. Alpöge's statement asks only about zeros with `re s > 0`, so it needs no functional
equation (nothing about `re s ≤ 0`). **So nothing was lifted**: no `Ports/AlpogeZeros/`, no `lakefile.lean` entry, no
files copied from `project-zeros`. The owner's "Lift the 62 files" is therefore not carried out; the line is proved
from the continuation already in the tree.

The Lean is in the tree: `Vendor/Whole/Dec16/DedekindLine/DedekindLine.lean`, module
`Vendor.Whole.Dec16.DedekindLine.DedekindLine`, namespace `RH.DedekindLine`, 22 theorems and lemmas. It is not imported
by `Vendor.lean` (a shared file, not edited here). It imports Mathlib, `OAI.NumberTheory.ExtendedRiemannHypothesis.Main`
and `.DedekindZeta`, `OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind` (all `Ports/OpenaiErh`, library
`OAIPort`), `Vendor.Whole.Dec14.ERHBridge.ERHBridge` and `Vendor.Whole.Dec14.AlpogeVerified.AlpogeVerified`. Pin:
rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with `lake build Vendor.Whole.Dec16.DedekindLine.DedekindLine` (that
build also rebuilt the out-of-date `.olean` of the unchanged `Vendor.Whole.Dec14.AlpogeVerified.AlpogeVerified`).
`Axioms.lean` here prints the axioms of all 22 into `axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`,
as are the two inputs from the OpenAI port. No `sorry`, `axiom` or `native_decide`; `scripts/forbidden-scan.sh` clean.

## Sources

- `Ports/OpenaiErh/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean:16`, `dedekindZeta_criticalLine`: for every
  number field `K : Type`, an entire `g` with `g 1 ≠ 0`, `g s = (s − 1) · NumberField.dedekindZeta K s` for `re s > 1`,
  and every zero with `0 < re s < 1` on `re s = 1/2`. Used for the continuation and for the strip.
- `Ports/OpenaiErh/OAI/NumberTheory/Transcendence/Arith/Artin/AnalyticDedekind.lean:116`, `excise_tendsto`: for
  `re s > 1`, `(∏_{v ∈ S} (1 − N v^{−s})) · ζ_K(s) → 1` over finite sets `S` of nonzero primes (the Euler product;
  `euler`, line 139, is the same as a `HasProd`). Used for `re s > 1` and for 3-4-1.
- Mathlib `NumberTheory/LSeries/Nonvanishing.lean`: the model. `re_log_comb_nonneg'` (line 221, private there) is reproved
  verbatim as `re_log_comb_nonneg`; the asymptotic argument of `LFunction_ne_zero_of_not_quadratic_or_ne_one`
  (line 353) is redone for `g`.
- Mathlib `NumberTheory/NumberField/DedekindZeta.lean:75`, `tendsto_sub_one_mul_dedekindZeta_nhdsGT` (class number
  formula) and `:69` `dedekindZeta_residue_ne_zero`.
- `Vendor/Whole/Dec14/ERHBridge/ERHBridge.lean:160` `eqOn_compl_one` (identity theorem on `ℂ ∖ {1}`), `:244`
  `statement_iff_port`; `Vendor/Whole/Dec14/AlpogeVerified/AlpogeVerified.lean:79` `cm_form_of_statement`, `:49`
  `Verified`; `Vendor/Whole/Dec13/AlpogeStatements/ExtendedRiemannHypothesis.lean:10` Alpöge's `Statement`.

## Which ζ_K

Every statement names `_root_.NumberField.dedekindZeta` (Mathlib's L-series of ideal counts). OpenAI's
`dedekindZeta_criticalLine` and the Euler product `excise_tendsto` are about the same constant: `Axioms.lean` checks
this by elaborating OpenAI's theorem against a statement written with `_root_.NumberField.dedekindZeta` (and Alpöge's
`Statement` by `rfl`), and the proofs here combine the two, which type-checks only because the constants agree.

Mismatch to know about: Mathlib's `NumberField.dedekindZeta K s` is the junk value `0` for every `re s ≤ 1`
(`dedekindZeta_eq_zero_of_re_le_one`, proved here). So "ζ_K(s) ≠ 0 on `re s = 1`" is false for Mathlib's function as
written and true for its continuation; the line theorems are about the continuation (`g / (s − 1)`, or any `Z`
holomorphic on `ℂ ∖ {1}` agreeing with Mathlib's function on `re s > 1`, which equals it there by the identity theorem).

## Theorems (`RH.DedekindLine`)

| Theorem | Statement |
|---|---|
| `re_log_comb_nonneg` | `0 ≤ 3 Re(−log(1−a)) + 4 Re(−log(1−az)) + Re(−log(1−az²))` for `0 ≤ a < 1`, `‖z‖ = 1` |
| `norm_factor_comb_le_one` | `‖(1−a)³(1−az)⁴(1−az²)‖ ≤ 1`, same hypotheses |
| `norm_euler_comb_le_one` | the same for the Euler factor of an ideal of norm `N ≥ 2` at `1+x`, `1+x+iy`, `1+x+2iy`, `x > 0` |
| `two_le_absNorm` | a nonzero prime of `𝓞 K` has norm `≥ 2` |
| `dedekindZeta_ne_zero_of_one_lt_re` | `re s > 1 → NumberField.dedekindZeta K s ≠ 0` |
| `one_lt_re_one_add` | `re(1+x)`, `re(1+x+iy)`, `re(1+x+2iy)` exceed `1` for `x > 0` |
| `norm_dedekindZeta_product_ge_one` | `1 ≤ ‖ζ_K(1+x)³ ζ_K(1+x+iy)⁴ ζ_K(1+x+2iy)‖` for `x > 0`, `y` real |
| `eq_div_of_eq` | on `re s > 1`, `ζ_K(s) = g s / (s − 1)` |
| `eq_residue` | a continuous `g = (s − 1) ζ_K` on `re s > 1` has `g 1 = dedekindZeta_residue K` |
| `one_ne_zero_of_eq` | hence `g 1 ≠ 0` |
| `ne_zero_of_re_eq_one` | **the line**: `Differentiable ℂ g → (∀ s, 1 < s.re → g s = (s − 1) * dedekindZeta K s) → ∀ t ≠ 0, g (1 + I t) ≠ 0` |
| `ne_zero_of_one_le_re` | same hypotheses: `∀ s, 1 ≤ s.re → g s ≠ 0` (`s = 1` included) |
| `dedekindZeta_eq_zero_of_re_le_one` | Mathlib's `NumberField.dedekindZeta K s = 0` for `re s ≤ 1` (junk value) |
| `continuation_ne_zero_of_one_le_re` | every `Z` holomorphic on `{1}ᶜ` with `Z = NumberField.dedekindZeta K` on `re s > 1` has `Z s ≠ 0` for `re s ≥ 1`, `s ≠ 1` |
| `exists_continuation` | such a `Z` exists, nonzero on `re s ≥ 1`, `s ≠ 1` |
| `isDedekindZeta_ne_zero_of_one_le_re` | the same in Formal Conjectures' `IsDedekindZeta` form |
| `alpoge_erh` | **`Alpoge.ExtendedRiemannHypothesis.Statement`** |
| `erh_bridge_copy` | the bridge's copy `RH.ERHBridge.ExtendedRiemannHypothesis.Statement` |
| `cm_form_all` | `RH.ERHBridge.CM.DedekindZetaZerosOnLine K` for every number field `K : Type` |
| `totallyReal_form`, `cm_form` | `CM.TotallyRealDedekindZetaZerosOnLine`, `CM.CMDedekindZetaZerosOnLine` |
| `verified_of` | `RH.AlpogeVerified.Verified` from its five other fields (`subspace`, `roth`, `ridout`, `abcRat`, `szpiro`) |

## How the line is proved

Suppose `g (1 + it) = 0`, `t ≠ 0`. As `x → 0⁺`: `ζ_K(1+x) = g(1+x)/x = O(1/x)` (`g` continuous); `ζ_K(1+x+it) =
g(1+x+it)/(x+it) = O(x)` (`g` differentiable at `1+it`, where it vanishes); `ζ_K(1+x+2it) = O(1)`. So the 3-4-1 product
is `O(x)`, but its norm is `≥ 1` by the Euler product: a contradiction. For `re s > 1`, `g s = (s − 1) ζ_K(s)` with both
factors nonzero; at `s = 1`, `g 1` is the residue, nonzero by the class number formula.

## What is proved, and what is only an identification

- Proved on the tree, standard axioms: everything in the table. `alpoge_erh` uses OpenAI's
  `dedekindZeta_criticalLine` (in the tree, `Ports/OpenaiErh`, standard axioms) for the strip and this module for
  `re s ≥ 1`. **Alpöge's ERH statement is now a theorem in the tree**, as are the totally real / CM forms of
  `RH.ERHBridge`.
- `RH.AlpogeVerified.Verified` still holds five hypotheses that are not in the tree (EffectiveSubspace, EffectiveRoth,
  EffectiveRidout, AbcInequalityRationals, SzpiroConjecture); `verified_of` removes only the `erh` field.
- Not lifted, not used: `project-zeros` (its functional equation `P/M14008` and Euler-product lemma `w404835`). The
  functional equation would be needed only for zeros with `re s ≤ 0`, which Alpöge's statement does not mention.

## The project-zeros map

`zeros_map.md` is a reading of Alpöge's `project-zeros`: what it proves and how, with [V]/[I] markers. It came from a
session scratchpad on 2026-12-17, with:
- its helper's notes, `zeros_map_helper_notes.md`;
- the scripts behind its cone figures, `ztools/`.

The review (`../../plans_2026-12-17/scratch_audit/review/849481793763.tsv`) notes:
- One slip in the map: `w404835` is in namespace `v648205.v481545`, not `w883580`.
- A flag from the helper's notes: `w991270` sets its split-prime set to `∅` before another lemma rebuilds it. Check it
  before relying on that step.

The map's paths point into Alpöge's sources as they sat in that scratchpad.
