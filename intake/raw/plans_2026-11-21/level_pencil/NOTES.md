# level_pencil — the levels' pencils summed over the level index (2026-11-21)

Tom: "Yes, build it" (the pencil at `q = 2` at each prime level as its full trace less the photon, the traces as coins,
summed over the levels with the Riesz weight, and what its nonnegativity says about `ζ`'s prime sum).

## Looked up first

The record already has every piece but the sum of the pencils: `plans_2026-11-20/level_join/HeckeTwoTrace.lean`
(`pencilRHSZ`, `pencilZ`, `pencilTrace_q` and `pencilTrace_nonneg_q` at the 58 certified levels, `levelSum`, `rieszW`,
`Sz_eq_levelSum`, `Gz_eq_levels`, the door `riemannHypothesis_of_levelRiesz`), `FamilyJoin.lean` (the family doors
`zeroFree_of_level_bound`, `zeroFree_of_levelSum_bound`), `latch_levels/NOTES.md` (the traces summed over levels are coin
sums). `ExponentDeficit.deficitTrace` is the record's `pencilZ`.

## In Lean: `LevelPencil.lean` (`RH.LevelPencil`, 12 theorems, no `sorry`, standard axioms; `build.sh`, 4 s)

- `pencilRHSZ_ge`, `pencilRHSZ_nonneg`: twelve times the cusp trace of the pencil,
  `5(p − 1) + 12 + 9(1 − χ₋₄) + 8(1 − χ₋₃) − 24(1 − χ₋₁₅) − 12(1 − χ₋₇)`, is `≥ 5p − 65`, and `≥ 0` at every `p ≥ 2`,
  from the characters' values alone. The traced pencil's nonnegativity uses no bound of Ramanujan.
- `levelSum_pencil`: with the Riesz weight over the primes `p ≤ x`, `Σ w·pencil = 5 Σ w (p − 1) − 7 Σ w − 9 Σ w χ₋₄ −
  8 Σ w χ₋₃ + 24 Σ w χ₋₁₅ + 12 Σ w χ₋₇`. The untwisted `Σ w` is `ζ`'s Riesz prime sum.
- `levelSum_one_eq_gz`, `levelSum_pencil_gz`: `Σ w = Gz(x) − (prime powers) + x log x − (1 + γ)x`.
- `gz_le_of_pencils`: unconditionally, `7 Gz(x) ≤ 5 Σ w (p − 1) + (twisted sums) + 7 (prime powers) − 7 x log x +
  7(1 + γ)x`: the one-sided bound on `Gz` that the levels' pencils give.

## Quick test: `scratch/level_pencil.py` (`.out`), primes to 10⁷

| x | Gz(x) | Gz/√x | bound from the pencils, R/7 | (R/7)/x² | level sum of the pencils |
|---|---|---|---|---|---|
| 10² | 1.722 | 0.172 | 2533 | 0.253 | 1.77·10⁴ |
| 10⁴ | 1.749 | 0.0175 | 3.50·10⁷ | 0.350 | 2.45·10⁸ |
| 10⁶ | 11.04 | 0.0110 | 3.57·10¹¹ | 0.357 | 2.50·10¹² |
| 10⁷ | 27.86 | 0.0088 | 3.57·10¹³ | 0.357 | 2.50·10¹⁴ |

The identity `levelSum_pencil_gz` checks at every `x`. The pencil count is `0` at `p = 3, 5, 7, 13` (no cusp space) and
meets `5p − 65` exactly. Every odd Hecke combination `Z = Σ c_m B(m)` gives the same picture: the mass part of
`Tr_cusp(Z(8 − B₂²)Z)` is `5(p − 1)/12 · cᵀAc`, `A[m, n] = Σ d` over `d | (m, n)` with `mn/d²` a square, and `A` is positive
definite (least eigenvalue 0.917, 0.889, 0.875 for odd `m ≤ 15, 45, 105`).

## Reading

- **No bound on ζ's prime sum comes out.** The level door needs `σ·Gz(x) ≤ C x^{1/2+ε}`. The levels' pencils give
  `Gz(x) ≤ 0.357 x²`, weaker than the trivial `Gz(x) = O(x)` from Mertens. Measured, `Gz` stays below `30` up to `10⁷`.
- **Why.** A trace sees only the average of a level's spectrum. Its mass part, `5(p − 1)/12 · cᵀAc`, is strictly positive
  for every Hecke combination and grows with the level, so it dominates every sum over levels. ζ's prime sum enters at
  relative size `log x / x`, and its zeros at relative size `x^{−1/2}`.
- **Ramanujan is not used.** The traced pencil is nonnegative from the coin count alone (`pencilRHSZ_nonneg`). The bound
  of Ramanujan constrains single eigenvalues; only a pencil on single vectors uses it, and that is the map of `hconv`
  (`plans_2026-11-21/hconv/HconvCore.lean`).
