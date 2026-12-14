# abc_row: old results from OpenAI's abc

Tom, 2026-12-14: "assume we have the most advanced math in the world here we're going to find a bunch of old stuff proven
if we through a row", "abc fell", "we have the openAI ABC".

The Lean is in the tree at `Vendor/Whole/Dec14/AbcRow/AbcRow.lean`, module `Vendor.Whole.Dec14.AbcRow.AbcRow`, namespace
`RH.AbcRow`. It has 9 theorems, all on the standard axioms (`Axioms.lean`, `axioms.out`).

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

## Route

These are joins, not a route to either root. No door applies them. `dag/backlog.tsv` files the module with `no door`.

Next candidates for the row are Hall's conjecture with exponent `1/2 − ε`, Brocard's `n! + 1 = m²` (it needs
`rad(n!) ≤ 4ⁿ`), Erdős–Woods, the Wieferich-free primes (Silverman), and Szpiro.
