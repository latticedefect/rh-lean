# connes2023riemannrochz — "Riemann-Roch for the ring ℤ" (Connes, Consani, 2023)

PDF: `connes2023riemannrochz.pdf` (9 pages), arXiv:2306.00456v1 [math.NT], 1 Jun 2023, fetched from `https://arxiv.org/pdf/2306.00456`
on 2026-11-14 (Tom: "Yes, read it", to the question whether its count is quadratic on the square). Read 2026-11-14 in full: §§1–5
and the references. Nothing here is verified except what `intake/raw/plans_2026-11-14/s_count/SCount.lean` proves.

## What it claims
- Theorem 1.1 = 5.1 (pp. 1, 8). For an Arakelov divisor `D` on the compactified `Spec ℤ`:
  `dim_𝕊 H⁰(D) − dim_𝕊 H¹(D) = ⌈deg₂ D⌉′ + 1`, `deg₂ = deg / log 2`; `⌈x⌉′` is right continuous, the ceiling for `x > 0`
  non-integer and `−ceiling(−x)` for `x < 0` non-integer. Genus 0; canonical divisor `K = −2{2}`, `deg₂ K = −2` (p. 2).
- §2 (pp. 2–4). `𝕊`-modules are pointed functors from finite pointed sets to pointed sets. For `X ⊂ A` containing `0`:
  `(HA)_X(k₊) = {a ∈ A^k : Σ_Z a_j ∈ X for every Z ⊂ k₊}` (Lemma 2.1); for `X = [−λ, λ] ⊂ ℝ` this is `Σ_{a_j>0} a_j ≤ λ` and
  `Σ_{a_j<0} (−a_j) ≤ λ` (Prop 2.2). A sum `x = Σ x_j` in an `𝕊`-module `F` means: some `z ∈ F(k₊)` has total `x` and
  marginals `x_j` (2.4). Dimension of a tolerant `𝕊`-module (Def 2.1): the least cardinality of a set `F ⊂ E(1₊)` of
  pairwise unrelated elements such that every `x` is related to a sum `Σ_F α_j j`, `α_j ∈ {0, 1}`.
- §3 (pp. 4–6). Lemma 3.1: `dim_𝕊 (ℤ)_{I_m}`, `I_m = [−m, m] ∩ ℤ`, is the least `#G`, `G ⊂ I_m`, such that every `j ∈ I_m` is
  `Σ_Z i` with every partial sum in `I_m`. Inequality (3.1): `#G ≥ log₂(2m + 1)`. Lemma 3.2: for `2^{n−1} ≤ a < 2^n` the least
  number of generators of `[−a, a]` is `n + 1`; generating sets listed for `a ≤ 15`. Theorem 3.3: for `deg D ≥ 0`,
  `dim_𝕊 H⁰(D) = ⌈deg₂ D⌉ + 1` (here `⌈x⌉` is the least integer `> x`).
- §4 (pp. 6–7). Lemma 4.1: the subset sums of `{(−2)^j : 0 ≤ j < n}` biject onto an interval of `2^n` integers (every integer
  is uniquely `P(−2)`, `P` with coefficients in `{0, 1}`; `ℤ = 𝕊[X]`, `1 + 1 = X + X²`). Prop 4.2: `H¹(D)` is the circle
  `ℝ/ℤ` with the tolerance `d(x, y) ≤ λ`, `λ = e^{deg D}`; its dimension is `m` for `2^{−m−1} ≤ λ < 2^{−m}`, `0` for `λ ≥ 1/2`.

## What it does not contain
No product of two copies of the curve, no surface, no tensor or smash product of the modules `H⁰(D)`, no divisor other than
those of the curve, nothing about the zeros of `ζ`.

## Where it is used
`intake/raw/plans_2026-11-14/s_count/` (`RH.SCount.GenS`, `GenS.two_pow_card` = (3.1), `GenS.succ_le_card` = the lower bound of
Lemma 3.2 (ii), `table_2023` = the listed generating sets for `a = 1, …, 15`, checked); `LIVE_PROOF.md` (2026-11-14);
`dag/STATE.md` §5.
