# frey_collapse — results (2026-12-14)

VERDICT: positive

Every prediction of `RH.FreyCollapse` holds at all 21 (triple, odd prime of abc) pairs and all 60 good primes tested;
0 failures (log.txt).

| check (Lean statement) | result |
|---|---|
| exactly two of `0, A, −B` meet mod p (`frey_roots`) | 21 of 21 |
| `Δ ≡ 0`, `c₄ ≢ 0` (`freyAB_Δ_eq_zero`, `freyAB_c₄_ne_zero`) | 21 of 21 |
| casewise c = `(B − A)(2A + B)(A + 2B)/(2(A² + AB + B²))`, `c² = A² + AB + B²` (`freyC_eq`, `freyC_sq`) | 21 of 21 |
| Sage split ⇔ `ε = 1` (`frey_split_iff`, `frey_padic`) | 21 of 21 (10 split, 11 non-split) |
| Sage `a_p = ε` (Mathlib's local factor `1 − εT`, `frey_padic`) | 21 of 21 |
| Sage conductor exponent 1 (`frey_conductorExponent_bad`) | 21 of 21 |
| `#E_ns(𝔽_{pᵏ}) = pᵏ − εᵏ`, k = 1, 2, 3 (`card_frey_mod_p`, `card_frey_tower`) | 63 of 63 counts |
| counting the node, `pᵏ + 1 − #W = εᵏ` (`ap_with_node_eq`, `card_frey_tower`) | 63 of 63 |
| Cayley map: injective, `u(P + Q) = u(P)u(Q)` on all pairs, `u(−P) = u(P)⁻¹`, `x = 4c/(u + u⁻¹ − 2)` (`toUnits`, `uOf_neg`, `x_eq_of_uOf`) | 21 of 21 primes, 13 132 pairs |
| non-split image in `μ_{p+1}` of 𝔽_{p²}, `p + 1` distinct values (`torus_equiv`) | 11 of 11 |
| good primes: brute-force `a_p` = Sage's, `a_p² < 4p` (`freyAB_matter`), conductor exponent 0 (`frey_conductorExponent_good`) | 60 of 60 |

The bad primes (log.txt has every line):

| triple | p | where | c | ε | Sage | #E_ns(𝔽_p), (𝔽_{p²}), (𝔽_{p³}) |
|---|---|---|---|---|---|---|
| 1 + 8 = 9 | 3 | p ∣ C | 1 | +1 | split I4 | 2, 8, 26 |
| 5 + 27 = 32 | 3 | p ∣ B | 1 | +1 | split I6 | 2, 8, 26 |
| 5 + 27 = 32 | 5 | p ∣ A | 2 | −1 | non-split I2 | 6, 24, 126 |
| 3 + 125 = 128 | 3 | p ∣ A | 2 | −1 | non-split I2 | 4, 8, 28 |
| 3 + 125 = 128 | 5 | p ∣ B | 2 | −1 | non-split I6 | 6, 24, 126 |
| 1 + 2·3⁷ = 5⁴·7 | 3 | p ∣ B | 2 | −1 | non-split I14 | 4, 8, 28 |
| 1 + 2·3⁷ = 5⁴·7 | 5 | p ∣ C | 1 | +1 | split I8 | 4, 24, 124 |
| 1 + 2·3⁷ = 5⁴·7 | 7 | p ∣ C | 1 | +1 | split I2 | 6, 48, 342 |
| 1 + 48 = 49 | 3 | p ∣ B | 2 | −1 | non-split I2 | 4, 8, 28 |
| 1 + 48 = 49 | 7 | p ∣ C | 1 | +1 | split I4 | 6, 48, 342 |
| 1 + 63 = 64 | 3 | p ∣ B | 2 | −1 | non-split I4 | 4, 8, 28 |
| 1 + 63 = 64 | 7 | p ∣ B | 6 | −1 | non-split I2 | 8, 48, 344 |
| 1 + 80 = 81 | 3 | p ∣ C | 1 | +1 | split I8 | 2, 8, 26 |
| 1 + 80 = 81 | 5 | p ∣ B | 4 | +1 | split I2 | 4, 24, 124 |
| 1 + 242 = 243 | 3 | p ∣ C | 1 | +1 | split I10 | 2, 8, 26 |
| 1 + 242 = 243 | 11 | p ∣ B | 10 | −1 | non-split I4 | 12, 120, 1332 |
| 32 + 49 = 81 | 3 | p ∣ C | 2 | −1 | non-split I8 | 4, 8, 28 |
| 32 + 49 = 81 | 7 | p ∣ B | 3 | −1 | non-split I4 | 8, 48, 344 |
| 2 + 3¹⁰·109 = 23⁵ | 3 | p ∣ B | 1 | +1 | split I20 | 2, 8, 26 |
| 2 + 3¹⁰·109 = 23⁵ | 23 | p ∣ C | 2 | +1 | split I10 | 22, 528, 12166 |
| 2 + 3¹⁰·109 = 23⁵ | 109 | p ∣ B | 107 | −1 | non-split I2 | 110, 11880, 1295030 |

A non-split prime turns split over 𝔽_{p²}: the count there is `p² − 1` in every non-split row (24 = 5² − 1,
8 = 3² − 1, ...), as `εᵏ = (−1)² = 1` says. The largest `|a_p|/2√p` at a good prime is 0.834 (p = 23 for 1 + 63 = 64
and 32 + 49 = 81, `a_p = 8`).

What this run does not test: the second ℓ-adic eigenvalue `εp` (cited, not proved, in the Lean); the prime 2.
