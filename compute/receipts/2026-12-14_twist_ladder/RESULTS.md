# twist_ladder — results (2026-12-14)

VERDICT: positive

Every check of the Lean statements in (A)–(C) holds (no stop condition hit), and the predictions for (D) hold:
`C ∩ π(C) = {0, 1}`, the twisted Turyn code has minimum weight exactly 16, the untwisted control 8.

## (A) the twist at n = 3..8 (models `Xⁿ + R(X)`, `R = 3, 3, 9, 3, 3, 29`, trace = bit `0, 3, 0, 5, 0, 5`)

Each polynomial is primitive (Sage `is_primitive`), and `Tr(z)` is bit `b` of `z` for every `z` (by squaring and by
Sage's `trace()`). `W(u, v)` was summed directly for every `u ≠ 0`, `v`; `W(u, v) = K(uv)` for all of them, and the
Walsh multiplicities are `(q − 1)×` the Kloosterman counts. The Kloosterman counts equal the Lean tables `spectrum_n`
(read from the Lean file) at every `n`.

| n | uniformity | `K(a)` values (count) | max `|W|` | `2^{(n+1)/2}` | `2·2^{n/2}` | `1 + 2·2^{n/2}` | almost bent | nonlinearity |
|---|---|---|---|---|---|---|---|---|
| 3 | 2 | −4 (1), 0 (4), 4 (3) | 4 | 4 | 5.657 | 6.657 | yes | 2 |
| 4 | 4 | −4 (4), 0 (6), 4 (4), 8 (2) | 8 | 5.657 | 8 | 9 | no | 4 |
| 5 | 2 | −8 (5), −4 (5), 0 (6), 4 (10), 8 (5), 12 (1) | 12 | 8 | 11.314 | 12.314 | no | 10 |
| 6 | 4 | −12 (6), −8 (7), −4 (12), 0 (13), 4 (6), 8 (9), 12 (8), 16 (3) | 16 | 11.314 | 16 | 17 | no | 24 |
| 7 | 2 | −20 (7), −16 (7), −12 (8), −8 (21), −4 (7), 0 (15), 4 (21), 8 (7), 12 (14), 16 (14), 20 (7) | 20 | 16 | 22.627 | 23.627 | no | 54 |
| 8 | 4 | −28 (8), −24 (16), −20 (8), −16 (18), −12 (24), −8 (16), −4 (32), 0 (17), 4 (16), 8 (20), 12 (16), 16 (16), 20 (16), 24 (20), 28 (8), 32 (5) | 32 | 22.627 | 32 | 33 | no | 112 |

Also at every `n`: `(K − 1)² ≤ 4q` for all `a`, `Σ K = q`, `Σ K² = q²`. The differential counts over all `a ≠ 0`, `b`
take only the values 0 and 2 at odd `n`; at even `n` the value 4 occurs exactly `q − 1` times (once per `a`).

## (B) `#E_a(𝔽_q) = q + K(a)`, the sign

For every `a ≠ 0`, `n = 3..8`, Sage's `EllipticCurve(F, [1, 0, 0, 0, a]).cardinality()` equals `q + K(a)`; brute-force
point counts agree for every `a` (including the node `a = 0`) at `n = 3..6`. So `t = q + 1 − #E_a = 1 − K(a)`
(`= −K*(a)` with the sum over `𝔽_q^×`), with `K` including the `x = 0` term. Hasse holds for every curve. Traces at
`n = 3`: `t = −3` (3 curves), `1` (3), `5` (1).

## (C) the tower, `n = 3 → 3k`

Embeddings `𝔽₈ → 𝔽_{2^{3k}}`, `αʲ ↦ β^{je}`, `e = 1, 27, 219, 585` (tables `[0..7]`, `[0, 1, 14, 15, 23, 22, 25, 24]`,
`[0, 1, 238, 239, 380, 381, 402, 403]`, `[0, 1, 937, 936, 1198, 1199, 1799, 1798]`), each additive and multiplicative
on all 64 pairs; these are the Lean `emb6_ok`, `emb9_ok`, `emb12_ok` tables.

| `K₈(a)` | `K₆₄` | `K₅₁₂` | `K₄₀₉₆` |
|---|---|---|---|
| −4 (a = 1) | −8 | −4 | 48 |
| 0 (a = 2, 4, 6) | 16 | 24 | −96 |
| 4 (a = 3, 5, 7) | 8 | −44 | 80 |
| 0 (a = 0, the node) | 0 | 0 | 0 |

`K_{8^k}(a) = 1 − V_k(1 − K₈(a), 8)` for every `a ≠ 0` and `k = 1..4`; at `a = 0` it fails (`K = 0`, predicted 16,
24, −96 at `k = 2, 3, 4`). The angle form `1 − 2·8^{k/2} cos kθ` agrees to 1e−9. `Tr_{nk} = Tr_n ∘ Tr_rel` and
`Tr_rel ∈ 𝔽_{2ⁿ}` for every `x` at `(n, k) = (3, 2), (3, 3), (4, 2), (2, 3)`.

## (D) Turyn one level up (Sage only; no Lean claim)

`C = RM(2, 5)` `[32, 16, 8]` built on the bit vectors of `𝔽₃₂` (weight distribution equal to Sage's `RM(2,5)`),
`π(C) = {c ∘ π}`, `π(x) = x⁻¹`.

| | twisted `T` (`x ∈ π(C)`) | control (`x ∈ C`) |
|---|---|---|
| `C ∩ π(C)` | dimension 1: `{0, 1}` | — |
| length, dimension | 96, 48 | 96, 48 |
| self-dual | yes | yes |
| doubly even | yes | yes |
| Sage `minimum_distance()` (GAP method) | did not finish in 300 s | did not finish in 300 s |
| minimum weight | **16 exactly** | **8 exactly** |
| words of minimum weight | **10230 exactly** | 1860 exactly (`= 3 × 620`, the weight-8 words of `C` in one block) |

The twisted minimum weight is exact: on two disjoint information sets covering all 96 coordinates every message of
weight `≤ 8` was enumerated, which finds every codeword of weight `≤ 17`; none has weight below 16 and 10230 have
weight 16 (400 random information sets found no other weight-16 word). The control is `C × C × C`
(`a + x, b + x` range over `C` and `a + b + x = (a + x) + (b + x) + x`), so its minimum weight is `d(C) = 8`.

The twist raises the minimum weight from 8 to 16. The extremal bound for a doubly-even self-dual `[96, 48]` code is 20;
`T` is not extremal, and nothing here bears on whether a `[96, 48, 20]` code exists.
