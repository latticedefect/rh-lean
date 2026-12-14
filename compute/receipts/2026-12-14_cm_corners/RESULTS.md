# cm_corners — results (2026-12-14)

VERDICT: positive

Every equality in the proposal holds (after run 1's script bug in the `p | conductor` rule was fixed; see RUN.md). The
context line is confirmed: at `x = 3` the period ratio `τ = iK'/K` has `j = 0`, but the torus of `sn` itself has
`j = 54000`.

| check | result |
|---|---|
| tree `B167`, `B3_167` against Sage's `hecke_matrix(2)`, `hecke_matrix(3)` at 167 | equal, entry for entry |
| `hecke_matrix(4, 6, 8, 9, 12)` against `B₂² − 2`, `B₂B₃`, `B₂³ − 4B₂`, `B₃² − 3`, `B₃(B₂² − 2)` | all equal |
| Eichler's formula at 167, `n = 1..12`: `Tr B(n)` against `Σ_{s² ≤ 4n} H_p(4n − s²)` | equal at all 12 |
| the same at `p = 5, 7, 11, 13, 23, 37, 101, 173`, `n = 1..30` (including `p | n`) | equal at all 240 |
| class-number formula and census, all 428 primes `5 ≤ p < 3000` (and `BrandtModule(p).dimension()` for `p < 400`) | no failure |
| `j(iK'/K)` against `256(x − 3)³/(x − 4)`, 14 values of `m` | max rel. diff `3.0e−50` |
| `j(iK'/(2K))` (`sn`'s torus) against `16(x + 12)³/(x − 4)²`, where `λ(τ) = m` | max rel. diff `5.7e−50` |
| `j` on `Re τ = 0`, `|τ| = 1`, `Re τ = ½` (12 points) | real, in `[1728, ∞)`, `[0, 1728]`, `(−∞, 0]` |
| `j` at the interior point `0.2 + 1.3i` | non-real (imaginary part `−3300.1`) |
| Weierstrass `j` over `ℚ(m)`: Legendre, `snCurve` | `256(m² − m + 1)³/(m²(m − 1)²)`, `16(m² + 14m + 1)³/(m(m − 1)⁴)` |
| post hoc: `hecke_matrix(167)` against the permutation matrix of `frob167` | equal; `W² = 1`, commutes with `B₂, B₃`, `Tr W = 11`, eigenspaces `13 + 2` |

The trace formula at 167 (the class numbers are in log.txt):

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `Tr B(n)` | 15 | 4 | 6 | 20 | 8 | 4 | 14 | 18 | 27 | 16 | 12 | 30 |
| `Σ_s H_p(4n − s²)` | 15 | 4 | 6 | 20 | 8 | 4 | 14 | 18 | 27 | 16 | 12 | 30 |

At `n = 1`: `H(4) + 2H(3) + 2H(0) = ½ + ⅔ + 83/6 = 15`, the class-number formula; the `½` (`Z[i]`, `j = 1728`) and `⅓`
(`Z[ρ]`, `j = 0`) are the two corners. At `n = 2`: `H(8) + 2H(7) + 2H(4) = 1 + 2 + 1 = 4` (thesis l. 1394). The zero
terms are splitting: `(−15/167) = (−20/167) = (−23/167) = 1`.

The class-number formula by residue class: `h = (p − 1)/12, (p + 7)/12, (p + 5)/12, (p + 13)/12` at `p ≡ 1, 5, 7, 11
(mod 12)`; at 167, `h = 180/12 = 15`.

Turok's corners: `256(x − 3)³/(x − 4)` is `1728, 0, 1728` at `x = 0, 3, 9/2`; `16(x + 12)³/(x − 4)²` (`sn`'s torus) is
`1728, 54000, 287496, 0, 1728` at `x = 0, 3, 9/2, −12, 36`.

Read: the trace formula's form (Gross's `H_p`, with the conductor rule) is right; at 167 it matches every trace through
`n = 12`, and the Lean module proves the identities for every `n` whose `B(n)` the tree has (`1, 2, 3, 4, 6, 8, 9, 12`).
The thesis's `j(x)` is right for the period ratio `τ = iK'/K` (the torus of `sn²`); the torus of `sn` is 2-isogenous to
it and has another `j`, which agrees at `x = 0` and not at `x = 3`.
