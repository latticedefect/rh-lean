# Connes–Consani's Riemann–Roch count for `ℤ`, and what it gives on a product

Tom 2026-11-14: "Yes, read it" (to: read Connes–Consani's Riemann–Roch for `ℤ` and test whether its count is quadratic on the
square; asked after `../sections/`, where the record's Arakelov count `h0Ar` was found to be linear on a product).

## Read

* `literature/papers/connes2023riemannrochz.pdf` (arXiv:2306.00456v1, 9 pp., over `𝕊`), in full.
* `literature/papers/connes2022riemannrochspecz.pdf` (arXiv:2205.01391v2, 26 pp., over `𝕊[±1]`), in full as text; Appendix B
  (the simplicial construction) for what it defines only.
* Not read: their references (Absolute algebra and Segal's Γ-sets; Segal's Gamma rings and universal arithmetic; `Spec ℤ` and
  the Gromov norm; On absolute algebraic geometry; Dundas–Goodwillie–McCarthy), so the smash product of `𝕊`-modules below is
  from the general definition (Day convolution), not from a source opened here.
* Looked up first: the index has no `𝕊`-module, Γ-set or generator count; sealed `RH.RiemannRochAttack.h0Ar`, `arakelov_rr`,
  `deg_le_h0Ar` are the other count of the same curve; `plans_2026-11-08/jacobian_specZ/` lists the `𝕊`-algebra Riemann–Roch
  as untouched. No earlier run or reading of these two papers.

## What the papers say (page numbers in the two `literature/papers/*.md` notes)

`H⁰(D)` for `D = a{∞}` is the set `[−e^a, e^a] ∩ ℤ` with its partially defined addition, as a functor on finite pointed sets.
Its dimension is the least number of generators: over `𝕊`, every element is a sum of a subset of the generators with all
partial sums in the interval, and the answer is `n + 1` for `2^{n−1} ≤ e^a < 2^n` (the digits of base `−2`); over `𝕊[±1]`,
signed sums with `Σ |α_j j| ≤ e^a`, and the answer is `⌈log₃(2n + 1)⌉` (balanced ternary). `H¹(D)` is the circle `ℝ/ℤ` with
the tolerance `d(x, y) ≤ e^a`; its dimension counts the digits needed to reach every point within that tolerance. The formula
over `𝕊` is `dim H⁰(D) − dim H¹(D) = ⌈deg₂ D⌉′ + 1`: a curve of genus 0 with canonical divisor `K = −2{2}`.

## What is in the file

`SCount.lean`, namespace `RH.SCount`, compiled by `test.sh` (`SCount.out`: no errors, no warnings, no `sorry`, the six
theorems printed have `[propext, Classical.choice, Quot.sound]`); Mathlib only; a row of `scripts/intake_modules.tsv`.

| name | statement | source |
|---|---|---|
| `GenS G m` | `G ⊆ [−m, m]` and every `j` of the interval is the sum of a subset of `G` whose partial sums stay in it | 2023, Lemma 3.1 |
| `GenS.two_pow_card` | a generating set has `2m + 1 ≤ 2^{#G}` | 2023, (3.1) |
| `GenS.succ_le_card` | for `2^{n−1} ≤ a`: `n + 1 ≤ #G` | 2023, Lemma 3.2 (ii), lower bound |
| `GenPM F n` | `F ⊆ [−n, n]` and every `x` is `Σ α_j j`, `α_j ∈ {−1, 0, 1}`, `Σ |α_j j| ≤ n` | 2022, §3 |
| `GenPM.three_pow_card` | a generating set has `2n + 1 ≤ 3^{#F}` | 2022, Prop 3.3 (i), lower bound |
| `table_2023` | the fifteen sets the paper lists for `a = 1, …, 15` generate (kernel `decide`) | 2023, §3 |
| `lemma_3_1_2022` | `{1}`, `{1, 3}`, `{1, 3, 9}` generate `‖Hℤ‖_n` for `n = 1, 4, 13` (kernel `decide`) | 2022, Lemma 3.1 |
| `two_needs_three` | `[−2, 2]` needs three generators over `𝕊` | 2023, §3 |

Control (not in the file): `¬ GenS {−7, −1, 2, 5} 8` and `¬ GenPM {1, 3} 5` are proved by the same tactic, and the false
`GenS {−7, −1, 2, 5} 8` is rejected. Not in Lean: the upper bounds for general `a` (the constructions of Lemma 3.2 and
Prop 3.3), `H¹` (Prop 4.2 / 4.1), the duality theorem, the functors themselves.

With the table and the lower bound, Lemma 3.2 (ii) is checked for `a ≤ 15`: each listed set has `n + 1` elements and no
smaller set generates.

## The question: is the count quadratic on the square? No.

1. **The papers have no square.** Neither has a product of two copies of the curve, a surface, a tensor or smash product of
   two `H⁰`, or any divisor that is not a divisor of the curve. The only product defined is the categorical one
   (2022, §2: `(F₁ × F₂)(F) = F₁(F) × F₂(F)`, `H(A × B) = HA × HB`).
2. **What their definitions give when two divisors meet:**
   * the sum of divisors (tensor over `ℤ`): `dim H⁰(D₁ + D₂) = ⌈deg₂ D₁ + deg₂ D₂⌉ + 1`. Additive, like the sealed `h0Ar`;
   * the internal Hom (2022, Lemma 5.1): `Hom_𝕊(‖Hℝ‖_λ, ‖Hℝ‖_μ) ≅ ‖Hℝ‖_{μ/λ}`. A map of `𝕊`-modules between two intervals is
     multiplication by one number. Where a field has `H⁰(D₁)^∨ ⊗ H⁰(D₂)` of dimension the product, here the Hom is again a
     module of the curve, of the difference of the degrees. In the record's terms: the only maps between the archimedean
     sections are the scalings.
3. **The smash product over `𝕊` (not in the papers; mine, not in Lean, not checked against a source).** By Day convolution,
   an element of `(F ∧ G)(1₊)` is a class of `(a ∈ F(m₊), b ∈ G(n₊), S ⊆ m × n)`: "the sum of `a_i ⊗ b_j` over `S`", where
   only rows (columns) with the same pattern may be merged.
   * On the digit part the count multiplies. The subset sums of `N` digits form the representable functor on `N₊` inside
     `H⁰(D)` (2023, Lemma 4.1); the smash product of the representables on `N₊` and `M₊` is the one on `(NM)₊`, whose count
     is `N · M`. So on digits, `deg₂ D₁ · deg₂ D₂`.
   * On the whole of `H⁰` it does not. `H⁰` has sums the digits do not have (the carries: `(1, 1)` is an admissible pair),
     and they make new elements in the smash product, e.g. the diagonal `1 ⊗ 1 + 1 ⊗ 1` on two rows and two columns, which
     is not `2 ⊗ 1`. Every bipartite pattern on `a × b` ones is a different element, so there are at least about
     `2^{ab}/(a! b!)` elements, and a counting argument gives at least about `ab / log₂(a! b!)` generators: for `a = b = 2^N`
     about `2^N/(2N)`, exponential in the degree `N`, not `N²`.
4. **So there are four counts on a product and none is a Riemann–Roch count of a surface:** `N + M` (tensor over `ℤ`), the
   count of the difference (Hom), `N · M` (digit part of the smash product), exponential (whole smash product, estimate).
   Each is a count for a product divisor `D₁ ⊠ D₂` only. The primitive part, where the zeros are, needs sections of a divisor
   that is not a product (the graph of a scaling), and for that one needs the square as a space; the papers do not have it.
5. **The curve itself is genus 0 in this count** (`K = −2{2}`, `H¹(D)` trivial for `deg D ≥ 0`). Nothing in the count of
   the curve refers to the zeros, as for any Riemann–Roch on a curve; the sealed `arakelov_rr` is the same statement with
   the other normalisation (`K = 0`, real-valued).

## What it does not say

* Nothing toward `widen_core_ge_three`. The reading closes the lead from `../sections/NOTES.md` ("a count that multiplies on
  a product"): the `𝕊` count multiplies only on the digit part, and that is the product part `2 d₁ d₂` again.
* Item 3 is a hand computation. If it is wanted in Lean it needs the functors on finite pointed sets and their smash product
  at level 1, which this file does not set up.
