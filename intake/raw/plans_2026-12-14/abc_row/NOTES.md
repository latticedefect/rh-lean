# abc_row: old results from OpenAI's abc

Tom, 2026-12-14: "assume we have the most advanced math in the world here we're going to find a bunch of old stuff proven
if we through a row", "abc fell", "we have the openAI ABC".

The Lean is in the tree at `Vendor/Whole/Dec14/AbcRow/`, namespace `RH.AbcRow`:
- `AbcRow.lean`: the row, 9 theorems;
- `AbcWire.lean`: its joins, 10 theorems;
- `AbcHeight.lean`: the stitch to Alpöge's height language, 12 theorems.

All 31 are on the standard axioms (`Axioms.lean`, `axioms.out`).

The input is OpenAI's `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`: for every `ε > 0` there is `K` with
`c < K · rad(abc)^{1+ε}` for all positive, pairwise coprime `a + b = c`. It is ported and built on our pin in
`../abc_port/` and is on the standard axioms.

## The row

| theorem | statement | from |
|---|---|---|
| `fermat_catalan_bound` | for every `δ > 0` there is `C` with `z^r ≤ C` whenever `x^p + y^q = z^r`, `x, y` positive and coprime, `p, q, r ≥ 1`, `1/p + 1/q + 1/r ≤ 1 − δ` | abc at `ε = δ/2` |
| `sum_inv_le` | `1/p + 1/q + 1/r < 1` ⇒ `≤ 41/42` (positive `p, q, r`; the extreme is `(2, 3, 7)`) | case analysis (`sum_inv_le_of_lt_one_nat`) |
| `fermat_catalan` | **the Fermat–Catalan conjecture**: finitely many triples `(x^p, y^q, z^r)` with `x^p + y^q = z^r`, `x, y` positive and coprime, `1/p + 1/q + 1/r < 1`, over all exponents | the bound at `δ = 1/42` |
| `fermat_catalan_fixed` | for fixed `p, q, r` with `1/p + 1/q + 1/r < 1`: finitely many coprime positive solutions `(x, y, z)` (the Darmon–Granville finiteness) | the bound |
| `asymptotic_fermat` | there is `N` with `xⁿ + yⁿ ≠ zⁿ` for all `n ≥ N` and coprime positive `x, y` | the bound at `p = q = r = n ≥ 6`, `δ = 1/2`, against `2ⁿ ≤ zⁿ` |
| `radical_le`, `radical_pow_mul_pow_mul_pow`, `pairwise_coprime_of_add` | `rad n ≤ n`; `rad(xᵃyᵇzᶜ) = rad(xyz)`; coprime `u + v = w` is pairwise coprime | Mathlib |

The bound works as follows. Put `c = z^r`. Then `x ≤ c^{1/p}`, `y ≤ c^{1/q}` and `z = c^{1/r}`, so
`rad(x^p y^q z^r) = rad(xyz) ≤ xyz ≤ c^{1/p+1/q+1/r}`. Abc at `ε = δ/2` gives
`c < K · c^{(1−δ)(1+δ/2)} ≤ K · c^{1−δ/2}`, hence `c^{δ/2} < K` and `c < K^{2/δ}`.

## Status outside

- **Fermat–Catalan.** Classically a consequence of abc; it is open without abc. Ten solutions are known, among them
  `1 + 2³ = 3²` and `2⁵ + 7² = 3⁴`. `fermat_catalan` counts value triples, so `1 + 2³ = 3²` is one triple, whatever the
  exponent on `1`.
- **Fixed exponents.** Darmon and Granville (1995) proved this without abc, through Faltings' theorem.
  `fermat_catalan_fixed` reaches it from abc.
- **Asymptotic Fermat.** Wiles proved all `n ≥ 3`. Here it is the classical abc corollary, not a proof of FLT. The FLT
  project's statement is in the record under `Vendor/FLT`.
- **Lehmer's conjecture** (`τ(p) ≠ 0`, the record's `LehmerTau`). It is not in this row and does not follow from abc as
  stated. The 2026 paper on prime values of `τ` (arXiv 2603.29970) is abc-conditional and is about a different
  question.

## Joins (`AbcWire.lean`; Tom: "wire it all up please")

| theorem | what it joins |
|---|---|
| `conjecture` | OpenAI's own `OAI.NumberTheory.ABC.Conjecture` (their Prop, with `K > 0` and `≤`), from their theorem |
| `naturalRadical_eq_radical` | Alpöge's `naturalRadical` is OpenAI's `radical` (`rfl`) |
| `naturalInequalityAt_exists` | Alpöge's `NaturalInequalityAt ε K` holds at every `ε > 0` for some `K` |
| `abc_of_alpoge` | `Alpoge.AbcInequalityRationals.Statement` implies OpenAI's `abc.variants.lt_constant_mul` statement |
| `fermatLastTheoremFor_eventually` | Mathlib's `FermatLastTheoremFor n` for every large `n` (coprime reduction by Mathlib's `fermatLastTheoremWith_of_fermatLastTheoremWith_coprime`) |
| `radical_eq_radical`, `abc_ufm` | OpenAI's `radical` is Mathlib's `UniqueFactorizationMonoid.radical` on `ℕ`; abc over `ℕ` in that radical |
| `abc_both_sides` | abc over `ℕ` with Mason–Stothers over `k[X]` (Mathlib's `Polynomial.abc`), one radical |
| `fermat_both_sides` | Fermat for large `n` over `ℕ` with Mathlib's `Polynomial.flt` over `k[X]` |
| `radical_pos` | `0 < rad n` |

Alpöge's abc over `ℚ` sits strictly above OpenAI's. His statement fixes the constant, `tower 3 (12n + 90)` at
`ε = 1/(n+1)`. OpenAI's theorem gives some constant. So his statement implies theirs (`abc_of_alpoge`), and theirs gives
his with an unnamed constant (`naturalInequalityAt_exists`). Nothing here proves his explicit constant.

His other abc statements cannot be reached from OpenAI's, which is over `ℚ` with an existential constant:
- `AbcInequalityFields` and `AbcInequalityRelative` are over number fields;
- `SzpiroConjecture` is effective, over number fields.

The function-field side is Mathlib's Mason–Stothers. It is a theorem about polynomials over a field, not about the
record's shtuka.

## The stitch at abc (`AbcHeight.lean`; Tom: "you should be stiching thhe two theores togther")

Alpöge's release is a height program with Vojta's inequality at the hub. His abc is stated in heights over a number field
`F` (`AbcInequalityFields`): for `x ≠ 0, 1`,
`absoluteLogHeight x ≤ (1 + ε) (logarithmicRadical x + log |disc F| / [F : ℚ]) + C`.
Here `logarithmicRadical x` sums `log N(v)` over the finite places `v` where `x` or `x − 1` is not a unit: the truncated
counting function of `ℙ¹ ∖ {0, 1, ∞}`. OpenAI's abc is stated in integers: `c < K rad(abc)^{1+ε}`. At `F = ℚ` the two are
one statement:

| theorem | what it says |
|---|---|
| `valuation_eq_one_iff`, `absNorm_eq_natGenerator` | a place `v` of `𝓞 ℚ` sees units as its prime `p` does, and `N(v) = p` |
| `padicValuation_div_eq_one_iff` | for coprime `a, b`: `a/b` is a `p`-unit iff `p ∤ a` and `p ∤ b` |
| `places_iff` | `x = n/d` or `x − 1` is a non-unit at `v` iff `p ∣ |n| · d · |n − d|` |
| `finsum_places_dvd` | a sum over such places is a sum over the prime factors |
| `logarithmicRadical_rat` | his `logarithmicRadical (n/d) = log rad(|n| · d · |n − d|)`, with OpenAI's radical |
| `absoluteLogHeight_rat` | his height of `n/d` is `log max(|n|, d)` |
| `exists_triple` | `|n|, d, |n − d|` reorder to a coprime `a + b = c` with `c ≥ max(|n|, d)` |
| `abc_height_rat` | OpenAI's abc gives his inequality at `ℚ`, for every `ε` with some `C` |
| `abc_of_height_rat` | his inequality at `ℚ` gives OpenAI's abc, at `x = a/c` |
| `abc_iff_height_rat` | at `ℚ` the two are equivalent, and both hold |

What his release adds over OpenAI's at abc:
- the explicit constants (`tower 3 (12n + 90)`, the `2^2^…` of `SharpInequalityAt`);
- every number field `F`, with the discriminant term;
- Szpiro, Roth, the subspace theorem and Mordell, which are the other faces of Vojta.

OpenAI's integer side meets the record's product formula: `OneSitePrice.total_drop_le`, `Σ_p v_p(Z) log p ≤ log |Z|`, is
the trivial direction, counted with multiplicity. abc is the hard direction, with each prime counted once.

## Status of each piece

- The ℚ joins (`abc_of_alpoge`, `naturalInequalityAt_exists`, `abc_iff_height_rat`) are proved.
- The function-field side (Mason–Stothers, polynomial FLT) is Mathlib's. It is not yet joined to the record's shtuka.
- `dag/backlog.tsv` files `AbcRow.lean` as feeding a door, and `AbcWire.lean` and `AbcHeight.lean` as doors.

Next candidates:
- Szpiro over `ℚ` through the Frey curve: the conductor is about `rad(abc)` and the discriminant about `(abc)²`, which puts
  abc on the elliptic curves the shtuka's supersingular places come from;
- Hall with exponent `1/2 − ε`, Brocard's `n! + 1 = m²`, Erdős–Woods, the Wieferich-free primes.
