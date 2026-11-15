# connes2022riemannrochspecz — "Riemann-Roch for Spec Z̄" (Connes, Consani, 2022)

PDF: `connes2022riemannrochspecz.pdf` (26 pages), arXiv:2205.01391v2 [math.AG], 8 Mar 2023, fetched from
`https://arxiv.org/pdf/2205.01391` on 2026-11-14 (Tom: "Yes, read it"). Read 2026-11-14 in full as text (`pdftotext`; the
formulas of §§3–5 and Appendix A checked line by line, Appendix B's simplicial construction read for what it defines only).
Nothing here is verified except what `intake/raw/plans_2026-11-14/s_count/SCount.lean` proves.

## What it claims
- Theorem 1.1 = 4.3 (pp. 2, 14). `dim_{𝕊[±1]} H⁰(D) − dim_{𝕊[±1]} H¹(D) = ⌈(deg D + log 2)/log 3⌉′ − 1_L(deg D)`, `⌈·⌉′` the odd
  extension of the ceiling, `L` an exceptional open set of finite measure (3.4).
- §2 (pp. 5–7). `O(D) ⊂ 𝔸_ℚ`; `ψ : ℚ × O(D) → 𝔸_ℚ`, `ψ(q, a) = q + a` (Weil's adelic setting); `H⁰(D)` is its kernel, the
  `𝕊[±1]`-module `‖Hℤ‖_{e^a}` for `D = a{∞}` (`k`-tuples of integers with `Σ |n_i| ≤ e^a`); `H¹(D)` its cokernel, `H𝔸_ℚ` with
  a tolerance relation (Prop 2.2). The only product defined is the categorical one, `(F₁ × F₂)(F) = F₁(F) × F₂(F)`.
- §3 (pp. 7–12). `F ⊂ [−n, n]` generates `‖Hℤ‖_n` iff every `x` is `Σ α_j j`, `α_j ∈ {−1, 0, 1}`, `Σ |α_j j| ≤ n`. Lemma 3.1:
  for `n = (3^k − 1)/2` the powers `3^i`, `i < k`, generate and `{−1, 0, 1}^k → [−n, n]` is bijective (balanced ternary; Witt
  vectors of `𝔽₃`). Prop 3.3: `dim_{𝕊[±1]} ‖Hℤ‖_n = ⌈log(2n + 1)/log 3⌉`. Theorem 3.4: `H⁰`'s dimension for `deg D ≥ −log 2`.
- §4 (pp. 12–14). Prop 4.1: `dim U(1)_λ = ⌈(−log λ − log 2)/log 3⌉` for `λ < 1/2`, `0` otherwise.
- §5 (pp. 14–18). Lemma 5.1: `Hom_𝕊(‖Hℝ‖_λ, ‖Hℝ‖_μ) ≅ ‖Hℝ‖_{μ/λ}`: a map of `𝕊`-modules between two real intervals is the
  multiplication by one real number `r`, `|r| λ ≤ μ`. Prop 5.2 (Pontryagin duality for tolerant modules). Theorem 5.3 (Serre
  duality): `H⁰(K − D) ≅ Hom(H¹(D), U(1)_{1/4})`, `K = −2{2}`.
- Appendix A (pp. 18–22): tolerance relations, tolerant `𝕊`-modules, Definition A.2 (dimension), Prop A.5
  (`H¹(D)` is the pull-back of `(ℝ/L, d)_λ`). Appendix B (pp. 22–26): the Γ-space of `ψ` by Dold–Kan.

## What it does not contain
No product of two copies of the curve, no surface, no smash product of the modules `H⁰(D)`; the internal Hom of Lemma 5.1
is the one place two divisors meet, and it is again a module of the curve (of the difference of the degrees).

## Where it is used
`intake/raw/plans_2026-11-14/s_count/` (`RH.SCount.GenPM`, `GenPM.three_pow_card` = the lower bound of Prop 3.3 (i),
`lemma_3_1_2022` = Lemma 3.1's generation at `k = 1, 2, 3`, checked); `LIVE_PROOF.md` (2026-11-14); `dag/STATE.md` §5.
