# vertex_walks — results (2026-12-14)

VERDICT: confirmed

Every hypothesis holds; no stop condition is hit. The Lean statements of `RH.VertexWalks` agree with Sage at five levels.

| check | result |
|---|---|
| (1) `heckeMat 2 B j` = Sage's `hecke_matrix(2^j)`, `j ≤ 9`, whole matrices | yes at 83, 167, 197, 263, 349 |
| (1) tree's `B167`, `Cert83.brandt` = Sage's `hecke_matrix(2)` | yes, both |
| (2) `Bᵏ = Σ_j m(k, j) 2^{(k−j)/2} T_{2^j}`, `k ≤ 12`, whole matrices (`ballot_expansion`) | yes at all five |
| universal `Σ_j m(k, j) 2^{(k−j)/2}`, `k ≤ 8` (`universalWalk_two`) | 1, 1, 3, 5, 15, 29, 87, 181, 543 |
| (4) photon's vertex-0 weight (`photon_weight`) | 0.036144578313253 = 3/83 to 2e−16; one photon column |
| (4) matter weight (`matter_weight`) | 80/83 |
| (4) largest matter `|λ|` (`abs_spec_matter`) | 2.639327 ≤ 2√2 = 2.828427 |
| (4) `|(Bᵏ)₀₀ − 3ᵏ·3/83| ≤ (80/83)(2√2)ᵏ`, `k ≤ 60` (`matter_bound`) | holds at every k; equality only at k = 0 |
| (4) `(B⁶⁰)₀₀/3⁶⁰` | 0.036160 → 3/83 = 0.036145, not 1/15 = 0.0667 |
| (5) `Tr T_{2^k}` on `M₂(Γ₀(167))` vs `Tr heckeMat 2 B167 k`, `k ≤ 6` | 15, 4, 20, 18, 38, 60, 144 both ways |

At vertex 0 of each level:

| p | class number | `(T_{2^j})₀₀`, j = 0..9 | `(Bᵏ)₀₀`, k = 0..9 | `(B⁴)₀₀` | departs at k |
|---|---|---|---|---|---|
| 83 | 8 | 1, 1, 1, 1, 1, 5, 13, 25, 41, 61 | 1, 1, 3, 5, 15, 33, 99, 253, 751, 2057 | 15 | 5 |
| 167 | 15 | 1, 1, 1, 1, 1, 1, 5, 9, 13, 33 | 1, 1, 3, 5, 15, 29, 91, 189, 611, 1341 | 15 | 6 |
| 197 | 17 | 1, 1, 1, 1, 1, 3, 5, 11, 27, 61 | 1, 1, 3, 5, 15, 31, 91, 215, 625, 1617 | 15 | 5 |
| 263 | 23 | 1, 1, 1, 1, 1, 1, 1, 1, 5, 17 | 1, 1, 3, 5, 15, 29, 87, 181, 547, 1197 | 15 | 8 |
| 349 | 29 | 1, 1, 1, 1, 1, 1, 3, 9, 15, 29 | 1, 1, 3, 5, 15, 29, 89, 189, 585, 1337 | 15 | 6 |

The reader's walk tables (`fresh_start` 68 lines 64–74, 69 lines 31–42) are right at all four of their levels. Their
readings are not: `(B⁴)₀₀ = 15` at class numbers 8, 15, 17, 23 and 29, so 15 is not `H(167)`; `H(263)` is 23, not 13;
and the departure is not "from k = 5" at every level (only 83 and 197 depart at 5; 167 and 349 at 6, 263 at 8). Each
level departs exactly where `(T_{2^j})₀₀` first exceeds 1.

Read: the bound `(80/3) sechᵏ η₂` is far from tight at small k (at k = 12 the ratio is 0.71 against 13.15), because the
matter eigenvalues stop at 2.64, inside the Ramanujan edge 2.83, and alternate in sign. It is what Ramanujan alone gives.
