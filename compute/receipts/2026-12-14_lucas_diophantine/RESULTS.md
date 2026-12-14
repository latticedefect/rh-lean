# lucas_diophantine — results (2026-12-14)

VERDICT: positive

Both hypotheses hold and no stop fired. A: with prime bases the only coincidence of two photon ladders in the box is
`31 = R_5(2) = R_3(5)`, and the shtuka's photon counts never coincide with each other or with a prime-base repunit. B: at
`q = 2`, `λ = ±1`, `|U_n| = 1` exactly at `n = 1, 2, 3, 5, 13` up to `n = 10⁴`; every hit in the scan of 601 matter pairs
solves its Nagell equation and lies at `n ≤ 13`.

## Lean checks (stops)

| statement | checked on | result |
|---|---|---|
| `lucasU_vacuum`: `R_m(q) = U_m(q + 1, q)` | `q ≤ 50`, `m ≤ 30` | holds |
| `ladder_dvd`: `R_m(q) ∣ R_{mk}(q)` | `q ≤ 50`, `m, k ≤ 30` | holds |
| `ladder_gcd`: `gcd(R_m, R_n) = R_{gcd(m, n)}` | `q ≤ 50`, `m, n ≤ 30` | holds |
| `photonCount_shtuka`: `photonCount(8k, p) = R_{4k}(p)(p^{4k−1} + 1)` | `p ≤ 50`, `k ≤ 6`; every photon count in A | holds |
| `lucas_norm`: `V_n² − (P² − 4Q)U_n² = 4Qⁿ` | `|P|, |Q| ≤ 12`, `n ≤ 40` | holds |
| `nagell_units`, `nagell_traces` | `n = 1, 2, 3, 5, 13` | `U = 1, 1, −1, −1, −1`; `V = 1, −3, −5, 11, −181` |

125 534 checks in all. `photonCount(8, 2) = 135 = 15 · 9`, `E₈`'s neighbour count.

## A. Photon-ladder coincidences `R_a(x) = R_b(y)`, `a, b ≥ 3`, value `≤ 10¹⁸`

| search | bases | values | coincidences |
|---|---|---|---|
| control | every integer `2 ≤ x ≤ 10⁴` | 35 921 | `31 = R_5(2) = R_3(5)`, `8191 = R_13(2) = R_3(90)` |
| primary | primes `≤ 10⁴` (1229) | 4 691 | `31 = R_5(2) = R_3(5)` |
| extension | primes `≤ 10⁶` (78 498) | 161 401 | `31 = R_5(2) = R_3(5)` |

The control finds both known Goormaghtigh solutions, so the search works. With prime bases 8191 drops out (its second
base is 90) and 31 is the only solution in the box.

Photon counts: 184 values `photonCount(8k, p) ≤ 10¹⁸` from the 168 primes below 1000 (`p ≤ 997` at `k = 1`; `p = 2` up to
`k = 7`). The smallest are `135` (`p = 2`), `1120` (`p = 3`), `19656` (`p = 5`), `32895` (`p = 2`, `k = 2`), `137600`
(`p = 7`).

| question | result |
|---|---|
| (i) `photonCount(8k, p) = photonCount(8k', r)`, `p ≠ r` | none |
| (ii) `photonCount(8k, p) = R_b(r)`, `r ≤ 10⁶` prime, `b ≥ 3` | none |
| (outside the proposal) `photonCount(8k, p) = R_b(x)`, any integer `x ≤ 10⁴`, `b ≥ 3` | none |

## B. `|U_n(λ, q)| = 1`

`q = 2`, `λ = ±1` (`D = −7`), `n ≤ 10⁴`: hits exactly at `n = 1, 2, 3, 5, 13`, with `V_n² + 7 = 2^{n+2}`:

| n | `U_n` | `V_n` | `V_n² + 7` |
|---|---|---|---|
| 1 | 1 | 1 | `8 = 2³` |
| 2 | 1 | −3 | `16 = 2⁴` |
| 3 | −1 | −5 | `32 = 2⁵` |
| 5 | −1 | 11 | `128 = 2⁷` |
| 13 | −1 | −181 | `32768 = 2¹⁵` |

(Outside the proposal) the direct count of `x² + 7 = 2^m`, `3 ≤ m ≤ 200`, gives the same five `(x, m)`.

Scan of every prime `q ≤ 100` and every `λ` with `λ² < 4q`, `n ≤ 2000`: 601 pairs, 29 degenerate (`λ = 0`, `(2, ±2)`,
`(3, ±3)`), each with `|U_n| = 1` only at `n = 1`; 572 non-degenerate, largest hit 13. The hit sets are symmetric under
`λ ↦ −λ`. Largest hit per non-degenerate pair: `n = 1` for 514 pairs, `2` for 44, `3` for 8, `5` for 2, `7` for 2, `13`
for 2. Every hit solves its Nagell equation `V_n² + |D| = 4qⁿ`. The pairs with a hit at `n ≥ 3` (`λ > 0`):

| q | λ | `|D|` | hits | the equation at the largest hit |
|---|---|---|---|---|
| 2 | 1 | 7 | 1, 2, 3, 5, 13 | `181² + 7 = 4 · 2¹³` |
| 3 | 1 | 11 | 1, 2, 5 | `31² + 11 = 4 · 3⁵` |
| 3 | 2 | 8 | 1, 3 | `10² + 8 = 4 · 3³`, i.e. `5² + 2 = 3³` |
| 5 | 1 | 19 | 1, 2, 7 | `559² + 19 = 4 · 5⁷` |
| 5 | 2 | 16 | 1, 3 | `22² + 16 = 4 · 5³`, i.e. `11² + 4 = 5³` |
| 17 | 4 | 52 | 1, 3 | `140² + 52 = 4 · 17³`, i.e. `70² + 13 = 17³` |
| 37 | 6 | 112 | 1, 3 | `450² + 112 = 4 · 37³`, i.e. `225² + 28 = 37³` |

## Read

* Each pair has finitely many hits, all at `n ≤ 13`, as Bilu–Hanrot–Voutier require (`n ≤ 30`). Hits beyond `n = 3` occur
  only at `D = −7, −11, −19` (`q = 2, 3, 5`, `λ = ±1`). That is consistent with BHV's list of defective Lucas pairs as I
  recall it; I did not check it against the paper.
* Across pairs the low hits do not thin out. `n = 2` is a hit whenever `λ = ±1`, at every `q`. `n = 3` is a hit whenever
  `λ² − q = ±1`, i.e. `q = λ² + 1` (2, 5, 17, 37 in range) or `q = 3`. Whether there are infinitely many primes `λ² + 1`
  is Landau's open problem. So "finiteness" here is per pair, not over all matter values.
* Two of the `n = 3` hits are classical: `5² + 2 = 3³` and `11² + 4 = 5³` are Fermat's solutions of `y³ = x² + 2` and
  `y³ = x² + 4`. Here they are the Frobenius of trace `λ = 2` at `q = 3` and `q = 5` cubed.
* Goormaghtigh with prime bases: in this box only 31 is found. It is a search, not a proof.
