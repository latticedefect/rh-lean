# mass_congruence — results (2026-12-14)

VERDICT: positive

The hypothesis holds at every prime of the ladder and at both primes of `ℚ(ζ₁₂)` over each: every one of the 1151
nontrivial Dirichlet characters mod 5040 is killed by a prime `p ≤ 23`, and the trivial character never fails. No stop.

| check | result |
|---|---|
| units mod 5040 with `u¹² ≢ 1` (`units_pow_twelve`) | 0 of 1152 |
| order of 11 mod 5040 (`exponent_units5040`) | 12 |
| ladder primes 691, 3617, 43867, 283, 617, 131, 593: prime, odd, prime to 5040, not dividing 12 (`ladderPrimes_spec`) | all |
| order of `ζ₁₂` in each residue field (both primes over each `ℓ`; each field has `ℓ²` elements) | 12 everywhere |
| the forms `Δ, E₄Δ, E₆Δ, E₄²Δ, E₄E₆Δ` against Sage's `CuspForms(1, w)` to `q⁵⁹`; `a₁₆(2)` | agree; 216 |
| exponent table against Sage's character values (40 characters × 1152 units) | 0 mismatches |
| characters by order | 1: 1, 2: 31, 3: 8, 4: 96, 6: 248, 12: 768 |

**(a), (b) The kill**, primes `p ≤ 10⁴` with `p ∤ 5040` (1225 primes), at both primes `𝔭` over each `ℓ`:

| `ℓ` | weight | form | nontrivial killed | survivors | largest first failure | trivial `χ` fails | first failure ≠ first `χ(p) ≠ 1` |
|---|---|---|---|---|---|---|---|
| 691 | 12 | `Δ` | 1151 / 1151 | 0 | 23 | 0 | 0 |
| 3617 | 16 | `E₄Δ` | 1151 / 1151 | 0 | 23 | 0 | 0 |
| 43867 | 18 | `E₆Δ` | 1151 / 1151 | 0 | 23 | 0 | 0 |
| 283 | 20 | `E₄²Δ` | 1151 / 1151 | 0 | 23 | 0 | 0 |
| 617 | 20 | `E₄²Δ` | 1151 / 1151 | 0 | 23 | 0 | 0 |
| 131 | 22 | `E₄E₆Δ` | 1151 / 1151 | 0 | 23 | 0 | 0 |
| 593 | 22 | `E₄E₆Δ` | 1151 / 1151 | 0 | 23 | 0 | 0 |

The same at both primes over each `ℓ` (14 rows in log.txt). The first-failure primes are 11 for 1056 characters, 13 for
88, 17 for 4, 19 for 2 and 23 for 1, at every `(ℓ, 𝔭)`. They are, character by character, the first prime with
`χ(p) ≠ 1`. The primes from 11 up generate `(ℤ/5040)ˣ` in five steps (`|H|` = 12, 144, 288, 576, 1152 at
11, 13, 17, 19, 23), so 23 is the smallest `x` with the primes in `[11, x]` generating the group, as predicted. The
1056 at 11 are the characters with `χ(11) ≠ 1`, `1152 − 1152/12`.

The trivial character never fails, so Ramanujan's congruence `τ(p) ≡ 1 + p¹¹ (mod 691)` and the six other Eisenstein
congruences hold at all 1225 primes. The primes where `ℓ` divides both sides are exactly primes `p ≡ −1 (mod ℓ)`:
1381, 5527, 8291 for 691; 1697, 5659, 6791 for 283; 2467, 3701, 9871 for 617; 523, 1571, 2357, 3929, 5501, 6287, 9431
for 131; 2371, 3557 for 593; none below `10⁴` for 3617 and 43867. In every case `gcd(w − 1, ℓ − 1) = 1`, so `−1` is the
only root of `x^{w−1} = −1` mod `ℓ`.

**(c) Only the primes `p ≡ 1 (mod ℓ)`** (the Lean's hypotheses; the run uses group theory here, not the traces):
- 691: below `10⁴` there are two such primes, 6911 and 8293. They generate a subgroup of order 72 and kill 1136 of the
  1151 characters (`1152 − 1152/72`). The primes `≡ 1 (mod 691)` generate `(ℤ/5040)ˣ` from `X = 35933` on (6911, 8293,
  11057, 20731, 35933).
- 3617: no prime `≡ 1 (mod 3617)` below `10⁴`. The first is 72341, and they generate the group from `X = 238723` on
  (72341, 137447, 173617, 195319, 238723).
- So the Lean's restriction to `p ≡ 1 (mod ℓ)` is a proof device. Dirichlet's theorem supplies those primes; the
  numerical kill uses every prime and is over by 23.
- Not checked: the traces at the primes above `10⁴` in these lists.

Read: the 691 congruence alone, with no Galois input, tells every character mod 5040 from the trivial one, and it does so
at the first prime where the character is not 1. The same holds for every prime of the rank-24 mass with its own
weight. Twisting `τ` by a nontrivial character mod 5040 always breaks the congruence at a prime `p ≤ 23`.
