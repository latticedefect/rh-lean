# abc_subspace: an effective abc from Alpöge's effective subspace theorem (2026-12-14)

Tom, 2026-12-14: "levent has the roth subspace which we should be able to use and work with"; standing rule: "put it
all in the tree".

The Lean is in the tree, not here: `Vendor/Whole/Dec14/AbcSubspace/AbcSubspace.lean`, module
`Vendor.Whole.Dec14.AbcSubspace.AbcSubspace`, namespace `RH.AbcSubspace`. It is **not yet imported by `Vendor.lean`**
(a shared file; the parent session adds it). It imports Alpöge's `EffectiveSubspace`, `RH.AbcRow.AbcHeight` (which
brings in OpenAI's abc), `RH.AbcFormalConjectures`, and Mathlib. Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`).
Built with `lake build Vendor.Whole.Dec14.AbcSubspace.AbcSubspace`. `Axioms.lean` here prints the axioms of its
38 theorems into `axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`. No `sorry`, no `native_decide`,
no new axiom.

## What this gives, in one line

**Conditional on Alpöge's effective subspace theorem** (`Alpoge.EffectiveSubspace.Statement`, a hypothesis, proof absent
upstream): for every coprime positive `a + b = c`,

`log c ≤ log 2 + B · (1 + log rad(abc))`, so `c ≤ 2 · e^B · rad(abc)^B`, with `B = singleBound 2 3 1 0 = 2^(96^76 · 2^14)`.

The exponent is `B`, a fixed, explicit, astronomically large number. It is **not** `1 + ε`. Every constant is explicit.

## Sources

- Alpöge's effective subspace statement: `Vendor/Whole/Dec13/AlpogeStatements/EffectiveSubspace.lean`.
  `affineHeight` line 29, `leftHandSide` line 35, `Frames` line 40, `singleBound` line 52,
  `exists_hyperplane_of_singleBound` line 63, `Statement` line 74; line 77 records that the proof is absent upstream.
- OpenAI's abc: `Ports/OpenaiErh/OAI/NumberTheory/ABC/Basic.lean` (`radical` line 12, `Conjecture` line 16);
  `Rational/Deduction.lean` line 45, `of_forbidden`, whose docstring says the constant is "deliberately ineffective".
  In the tree as `RH.AbcRow.conjecture` (`Vendor/Whole/Dec14/AbcRow/AbcWire.lean` line 30).
- Places of `𝓞 ℚ`: `RH.AbcRow.absNorm_eq_natGenerator` and `natGenerator_injective`
  (`Vendor/Whole/Dec14/AbcRow/AbcHeight.lean` lines 65, 75); `RH.AbcRow.radical_pos` (`AbcWire.lean` line 52).
- Alpöge's explicit abc to Formal Conjectures: `RH.AbcFormalConjectures.fc_all_of_port`
  (`Vendor/Whole/Dec14/AbcFormalConjectures/AbcFormalConjectures.lean` line 267).
- Mathlib (pinned), used directly:
  - `NumberField.prod_abs_eq_one`, the product formula (`NumberTheory/NumberField/ProductFormula.lean` line 97);
  - `NumberField.mulHeight_eq` (`NumberTheory/Height/NumberField.lean` line 127), which shows Alpöge's
    `relativeLogHeight` is Mathlib's `Height.mulHeight`;
  - `Height.logHeight_smul_eq_logHeight`, scaling invariance (`NumberTheory/Height/Basic.lean` line 552);
  - `Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one` and `Rat.logHeight_eq_max_abs_of_gcd_eq_one`
    (`Height/NumberField.lean` lines 479, 509);
  - `FinitePlace.norm_eq_one_iff_notMem` (`NumberField/Completion/FinitePlace.lean` line 295);
  - `Rat.HeightOneSpectrum.natGenerator_dvd_iff` (`Padics/HeightOneSpectrum.lean` line 98);
  - `Rat.infinitePlace_apply`, `Rat.isReal_infinitePlace` (`NumberField/InfinitePlace/Basic.lean` lines 556, 567);
  - `NumberField.discr_rat`.

## The argument (as proved)

Over `K = ℚ`, with `r = 2` variables, `R = 3` forms and `n = 0`, the required exponent is `r + 1/(n+1) = 3`, and
`finrank ℚ ℚ = 1`. Let `m = max(a, b)` (no WLOG needed).
- **Data.** `x = (a, b)`. The forms are `X`, `Y`, `X + Y`. `T` is the set of finite places at the primes of `S`.
- **Choice.** At `∞`: `X, Y`. At `p ∈ T`: `X + Y, X` if `p ∣ c`, else `X, Y`. Each pair has nonzero determinant, so
  `Frames` holds.
- **Norms.** At `∞` the norm is `m`. At every `p` it is `1`, by coprimality. So `affineHeight x = log m`.
- **Left-hand side.** At each `p ∈ T` the two chosen values multiply to `|abc|_p`: if `p ∣ c` then `p ∤ b`, and if
  `p ∤ c` then `|c|_p = 1`. Every prime of `abc` is in `S`, so the product over `T` is the product over all `p`, and the
  product formula makes it `1/(abc)`. Then the left-hand side is `(a/m)(b/m)/(abc) = 1/(m²c) ≤ m⁻³ = exp(−3 · affineHeight x)`,
  because `c ≥ m`.
- **The other terms.** `listHeight = 0`: the heights of `(1,1,0)`, `(1,0,1)` and `(1,1,1)` are `0`. `log |disc ℚ| = 0`.
  `Σ_{v∈T} log N(v) = Σ_{p∈S} log p`.
- **Contradiction.** Suppose `log m > B(1 + Σ log p)`. Then the hypothesis gives `y ≠ 0` with `y ⊥ x` and
  `affineHeight y ≤ 4² · 3² · (1 + 0) = 144`. But `y = λ(b, −a)` with `λ ≠ 0`, and the height is invariant under scaling,
  so `affineHeight y = log m`. Then `log m ≤ 144 < B`, which contradicts the assumption.
- **End.** `log m ≤ B(1 + Σ log p)`. Since `c ≤ 2m`, `log c ≤ log 2 + B(1 + Σ log p)`.

The brief I was given had the right argument; each step above is a theorem in the module. One small difference: no
WLOG `a ≤ b` is needed, because the bound is on `max(a, b)`.

## Theorem table (38 theorems, all on the standard axioms)

| Theorem | Statement |
|---|---|
| `log_two_two`, `singleBound_eq` | `singleBound 2 3 1 0 = 2 ^ (96 ^ 76 * 2 ^ 14)`. Here `16·6 = 96`, `3·2 + 70 = 76`, and `2⁷ · 1⁶ · (log₂ 2 + 1)⁷ = 2¹⁴` |
| `lt_singleBound` | `144 < B` |
| `relativeLogHeight_eq_mulHeight`, `affineHeight_rat` | Alpöge's heights are Mathlib's `Height.mulHeight`, `Height.logHeight` (over `ℚ`, `affineHeight = logHeight`) |
| `gcd_eq_one`, `iSup_fin_two` | small helpers |
| `affineHeight_pair`, `affineHeight_nat_pair` | `h(u, v) = log max(|u|, |v|)` for coprime integers; `h(a, b) = log max(a, b)` |
| `affineHeight_unit` | an integer tuple with first entry `1` and entries in `[−1, 1]` has height `0` |
| `mult_rat`, `prime_prime`, `prime_injective`, `mem_range_prime`, `absNorm_eq_prime` | the finite places of `ℚ` are the primes, each of norm `p`; the infinite place is real |
| `natCast_eq_one` | `|m|_v = 1` when the prime of `v` does not divide `m` |
| `finprod_natCast` | the product formula at `N ≥ 1`: `∏_v |N|_v = 1/N` |
| `mem_places`, `sum_log_absNorm` | `T = places S`, and `Σ_{v∈T} log N(v) = Σ_{p∈S} log p` |
| `listHeight_forms` | `listHeight (X, Y, X+Y) = 0` |
| `pair_independent`, `frames` | Alpöge's `Frames` for the choice |
| `gcd_pair`, `pair_eq_comp`, `infiniteNorm_pair`, `finiteNorm_pair`, `dot_forms` | the norms of `(a, b)`: `max(a, b)` at `∞`, `1` at every `p`; the forms' values `a`, `b`, `a + b` |
| `prod_choice` | at each `p ∈ T` the chosen values multiply to `|abc|_p` |
| `leftHandSide_eq` | left-hand side `= (a/m)(b/m)(abc)⁻¹` |
| `affineHeight_of_orth` | nonzero `y ⊥ (a, b)` has `affineHeight y = log max(a, b)` |
| `log_max_le_of_subspace` | **core**: `Statement →` `log max(a, b) ≤ B(1 + Σ_{p∈S} log p)` for S-unit coprime `a + b = c` |
| `log_le_two_mul_max` | `log c ≤ log 2 + log max(a, b)` |
| `abc_sunit_of_subspace` | **S-unit form**: `Statement →` `log c ≤ log 2 + B(1 + Σ_{p∈S} log p)` when every prime of `abc` lies in `S` |
| `log_radical` | `log rad N = Σ_{p ∣ N} log p` |
| `abc_effective_of_subspace` | **main**: `Statement →` `log c ≤ log 2 + B(1 + log rad(abc))` for coprime positive `a + b = c` |
| `abc_effective_mul` | `Statement →` `c ≤ 2 e^B rad(abc)^B` |
| `abc_effective_shape` | the same, in OpenAI's `Conjecture` shape (`0 < c`, rpow exponent `(B : ℝ)`) |
| `tie` | together: OpenAI's `Conjecture` (proved, ineffective); `Statement →` `c ≤ 2e^B rad^B` (effective, exponent `B`); Alpöge's `AbcInequalityRationals.Statement →` the three Formal Conjectures abc statements |

## What is proved, and what is only a hypothesis or a reading

- **Proved**, on the standard axioms: every theorem in the table. The arithmetic of `B` is proved in Lean, so no
  numerical receipt was needed. No numerical checks were run.
- **Hypothesis, not proved anywhere in the tree:** `Alpoge.EffectiveSubspace.Statement`; the upstream proof is absent.
  Every effective abc theorem here is an implication from it. `tie`'s third part also takes Alpöge's
  `AbcInequalityRationals.Statement` as a hypothesis.
- **Not checked:** whether the hypothesis is consistent. Nothing here shows it is true, and nothing shows it is false.

## Exponent `B`, not `1 + ε`; Alpöge's abc does not follow this way

- What this gives is exponent `B = 2^(96^76·2^14)`. OpenAI's theorem has exponent `1 + ε` with an unnamed constant.
  Alpöge's own abc statement (`AbcInequalityRationals.Statement`) has `c ≤ tower 3 (12n + 90) · rad^{1 + 1/(n+1)}`, and it
  does **not** follow from the subspace statement by this argument.
- Why: the subspace hypothesis only says that `affineHeight x` is at most `singleBound · (1 + listHeight + log|disc| + Σ log N(v))`.
  That threshold is linear in `log rad` with coefficient `singleBound ≥ B`, so the best possible output is
  `log c ≤ B · log rad + O(B)`.
- The slack in `hle` (`1/(m²c)` against the required `m^{-(2+δ)}`) does not help. It only lets us take `n = 0`, the
  smallest `singleBound`. It does not change the shape of the threshold.
- Reasoning only, not formalized: lifting to more variables does not help either. One could take `r = N + 1` and the
  Veronese vector `(a^N, a^{N−1}b, …, b^N)`, of height `N log m`. This gives at best
  `log m ≤ (singleBound (N+1) R 1 n / N) · (…)`. `singleBound` grows like `2^((16(r+R+1))^(3r+70)…)` in `r`, so the ratio
  only gets worse.
- I found no way to do better than exponent `B` from this statement.
- Background, from memory and **not checked in this session**: no unconditional bound `c ≤ K · rad^κ` with any fixed
  `κ` (the "weak abc") is known. The best unconditional results (Stewart–Yu) are exponential in a power of `rad`. If
  that is right, Alpöge's effective subspace statement is strong: through this module, it implies the weak abc with an
  explicit `κ`.

## EffectiveRoth and EffectiveRidout (same folder)

Both need the approximated number to have degree at least 2:
- `EffectiveRoth.lean` line 17: `hf : 2 ≤ f.natDegree`, with `f` irreducible over `ℚ`.
- `EffectiveRidout.lean` line 38: `RidoutWith C : ∀ d t, 2 ≤ d → …`, also irreducible.

A rational `α`, which is what an abc triple would supply (`a/c`), is excluded, so neither gives abc directly. I spent no
further time on them; nothing was formalized for them.

## Lean notes, for whoever edits this next

The kernel will not evaluate `2 ^ (96^76 · 2^14)`: the exponent does not fit in 32 bits, and the kernel stops with an
error rather than failing quietly. Asking it to compare `singleBound 2 3 1 0` with a `2 ^ …` term by `rfl` or `unfold`
triggers exactly that.
- `singleBound_eq` therefore goes through the equation lemma `singleBound.eq_1`.
- Downstream, `B` is opaque. Never `simp` a goal that contains it: `simp` tried to reduce it and hit the recursion limit.

## Since 14 Dec: the hypothesis is verified outside the tree

Sutherland's report lists the Alpöge statement this module takes as hypothesis among the 41 proved in the
Alpöge–Anonymous–Claude projects (Lean v4.34.1, not in this tree). `RH.AlpogeVerified` bundles the verified statements
as one hypothesis, `Verified`, and states what they close; the record with hashes is
`intake/raw/plans_2026-12-14/alpoge_verified/NOTES.md`.
