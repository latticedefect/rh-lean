# The shed ω cell vs OpenAI's L(η, s) (2026-10-20)

Script: `omega_cell_par.sage p NMAX NCPU`. It computes the theta series of all ideal products with Sage
`@parallel` and assembles the B(n) as Sage does; the result matches `hecke_matrix(n)` for n ≤ 12.
Output for p = 167, NMAX = 400: `omega_167.out`. Level 11 was the smoke test.

## Level 167 (H = 15; ω cell = class 11, 6 units; i cell = class 0, 4 units)

### 1. The split holds exactly below p/3
r_O(n) = r_ℤ[ω](n) = 6·Σ_{d|n} χ₋₃(d) for every n < 56 = ⌈167/3⌉. The first extra elements have norm 56.
So B(n)_ωω = Σ_{d|n} χ₋₃(d), the coefficients of ζ_K(s) for K = ℚ(√−3), for n < p/3. Level 11 gives
the same with threshold 4 = ⌈11/3⌉.

### 2. The Schur complement does not give 1/L(η, s)
Here 𝔅(s) = Σ B(n) n⁻ˢ, with Dirichlet inversion of the matrix series (B(1) = I, and the Hecke
algebra is commutative).

| η | [𝔅⁻¹]_ωω first differs at | 1/𝔅_ωω first differs at |
|---|---|---|
| 1∘N (ζ_K) | n = 4 | n = 56 |
| χ₋₄∘N | n = 9 | n = 57 |

The coefficients at ℓ² for ℓ = 2, 3, 5, 7 (η = 1):

| | 4 | 9 | 25 | 49 |
|---|---|---|---|---|
| 1/L(η) | −1 | 0 | −1 | 1 |
| [𝔅⁻¹]_ωω | 2 | 3 | 5 | 7 |

The inverse of the full matrix series has the weight-2 Euler factors 1 − B(ℓ)ℓ⁻ˢ + ℓ·ℓ⁻²ˢ, so its ℓ²
coefficient is ℓ. ζ_K's factors have χ₋₃(ℓ) there. So the Schur complement at the shed cell, which is
1/[𝔅⁻¹]_ωω, sees the weight-2 Hecke structure of the rest of the module, not OpenAI's L(η, s).

The scalar inverse 1/𝔅_ωω matches 1/L(η, s) exactly below the threshold. That is just Dirichlet
inversion of part 1, nothing more.

### What it means for LemmaA
* **Tower limit (true, elementary):** along levels p ≡ 2 mod 3, lim_{p→∞} B_p(n)_ωω = Σ_{d|n} χ₋₃(d)
  for each fixed n. The ω cell's diagonal Brandt series converges coefficientwise to ζ_K(s), and its
  χ-twist to L(χ∘N, s).
* **Limits:**
  1. This is L, not 1/L.
  2. The convergence is in Dirichlet coefficients, not in the time evolution e^{i log x·A} that
     LemmaA uses.
  3. Brandt entries depend only on norms, so they see only η = χ∘N. The cubic and sextic symbols at
     the core of OpenAI's proof do not factor through the norm and are invisible here.
