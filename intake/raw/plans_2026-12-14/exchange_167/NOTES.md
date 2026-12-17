# exchange_167: at level 167, 83 plays the part that 691 plays at rank 16 (2026-12-14)

Tom, 2026-12-14: "Put it all in". This piece: the neighbour exchange of `RH.ExchangeCoupling` (rank 16, two classes, 691)
taken to the 15-class quaternion genus of level 167, with its reciprocity shown to be the thesis's "chirality".

The Lean is in the tree, not here: `Vendor/Whole/Dec14/Exchange167/Exchange167.lean`, module
`Vendor.Whole.Dec14.Exchange167.Exchange167`, namespace `RH.Exchange167`. It imports `Vendor.Nov01.RicciBrandt.BrandtMatrix167`,
`Definitions.Def_RH_Thesis_BrandtData_Eichler`, `Definitions.Def_RH_Thesis_Ramanujan167`,
`Definitions.Def_RH_Thesis_RicciBrandt167`, `Vendor.Whole.Nov17.EisensteinIndex`,
`Vendor.Whole.Dec13.ExchangeCoupling.ExchangeCoupling` and Mathlib (all built before this module). Pin: rh-lean's (Lean
v4.33.1, Mathlib `0df444a`). Built with `lake build Vendor.Whole.Dec14.Exchange167.Exchange167` (7.5 s). `Axioms.lean` here
prints the axioms of its 64 theorems into `axioms.out`: every one is within `[propext, Classical.choice, Quot.sound]`, no
`sorry`, no `native_decide`. Not yet in `Vendor.lean`, `scripts/intake_modules.tsv` or `dag/backlog.tsv` (shared files,
left to the session that commits).

## Sources

`new-physics/thesis_final`:
- Chapter 5 §5.1.6, `05_brandt_hamiltonian/chapter.md` lines 296–301: the weights `w = |Aut E|/2` (2 at vertex 0, `j = 1728`;
  3 at vertex 11, `j = 0`; 1 elsewhere) and the relation `B_ij w_j = B_ji w_i`, `B D = D Bᵀ`.
- Line 2224: the self-loops of `B₂` are `1, 2, 1` at vertices `0, 12, 14`, trace 4.
- §5.5.6 line 5461: `Q_b(3) = 8217 = n_c²·β₀·ord(19 mod 167)`, the product of the 12 orbit-b ("matter") `ω²`.
- Chapter 7 §7.4.1, `07_mass_spectrum/chapter.md` lines 2501–2523, and Chapter 10 §10.5, `10_sm_lagrangian/chapter.md`
  lines 2552–2580: the chiral entries `B₂[i,j] ≠ B₂[j,i]`, 4 of them at `p ≡ 11 (mod 12)`.

The rank-16 module mirrored: `Vendor/Whole/Dec13/ExchangeCoupling/ExchangeCoupling.lean` (`detailed_balance`,
`coupling_eq`, `mass_rank16`, `piEpiD_eq_691`, `gap_dvd_691`). The `T₂` Eisenstein congruence already in the tree:
`Vendor/Whole/Nov17/EisensteinIndex.lean` (`index167`, `eisenstein_congruence167`, on `RH.FillM8.c167`).

## Data: what was used, nothing re-entered

| object | tree name | where |
|---|---|---|
| `B₂(167)` | `RH.Thesis.Framework.Brandt.B167` | `Definitions/Def_RH_Thesis_Framework_Brandt.lean` |
| `B₃(167)` | `RH.Thesis.Framework.Brandt.B3_167` | `Vendor/Nov01/RicciBrandt/BrandtMatrix167.lean` |
| weights `w` | `RH.Thesis.BrandtData.eichlerWeights` | `Definitions/Def_RH_Thesis_BrandtData_Eichler.lean` |
| photon `6/w` | `RH.Thesis.Ramanujan167.mass167` | `Definitions/Def_RH_Thesis_Ramanujan167.lean` |
| `Q_b` | `RH.Thesis.RicciBrandt167.Q12Mat` | `Definitions/Def_RH_Thesis_RicciBrandt167.lean` |

Cross-checks by the kernel: `w·mass167 = 6` (`w_mul_mass`), `Σ mass167 = 83` (`mass_sum`), `B₂B₃ = B₃B₂`
(`hecke_commute`), row sums 3 and 4, and `RH.FillM8.c167` (the ordering of `EisensteinIndex`) is `B₂` relabelled by
`σ = [4, 6, 5, 8, 11, 3, 14, 12, 13, 7, 1, 0, 9, 2, 10]` with masses `mass167` (`c167_relabel`). The only new data are
the triangular elimination certificates `E2, R2, E3, R3` (14×14 integers) for the two cusp determinants, computed with Sage
(Gaussian elimination over `ℚ` without pivoting, each row scaled to clear denominators) and checked by the kernel
(`cert_two`, `cert_three`).

## What it says

| Theorem | Statement |
|---|---|
| `p_mod`, `w_census`, `w_pos` | `167 ≡ 11 (mod 12)`; `w 0 = 2`, `w 11 = 3`, 13 classes with `w = 1`, one with 2, one with 3 |
| `eichler_mass`, `eichler_mass_eq` | `Σ 1/w_i = 83/6 = (167 − 1)/12` |
| `w_mul_mass`, `mass_sum` | `mass167 = 6/w`, `Σ mass167 = 83` |
| `pi167`, `pi167_eq_mass`, `pi167_sum` | `π_i = 6/(83 w_i) = mass167_i/83`, `Σ π = 1` |
| `rowsum_two/three`, `vacuum_two/three` | `B_q 1 = (q + 1)·1` (the last two are the tree's `b167_photon_eigenvector`, `b3_167_four_regular`) |
| `photon_two/three` | `mass167 · B_q = (q + 1)·mass167` |
| `hecke_commute` | `B₂ B₃ = B₃ B₂` |
| `c167_relabel` | `RH.FillM8.c167` is `B₂` relabelled by `σ`, masses `mass167` |
| `reciprocity_two/three` | `B_ij w_j = B_ji w_i` for `B₂` and `B₃` |
| `photon_balance_two/three`, `detailed_balance_of`, `detailed_balance_two/three` | `π_i B_ij = π_j B_ji` |
| `chiral_iff` | for any `T` with `T_ij w_j = T_ji w_i`: `T_ij ≠ T_ji ↔ T_ij ≠ 0 ∧ w_i ≠ w_j` |
| `chiral_at_heavy` | so an asymmetric entry touches a class of weight 2 or 3 |
| `chiral_two` | the asymmetric entries of `B₂` are exactly `(0,1), (1,0), (2,11), (11,2)` (the thesis's 4) |
| `chiral_three` | those of `B₃` are exactly `(0,5), (5,0), (0,10), (10,0), (11,13), (13,11)` |
| `exchange` | `½ Σ_{i≠j} π_i T_ij / r` (definition) |
| `exchange_fin_two`, `exchange_two_classes` | with two classes it is `π_0 T_01 / r`; at the rank-16 data it is `RH.ExchangeCoupling.coupling_eq`'s `π_E π_D (b + c)/N` |
| `exchange_eq_selfLoops` | rows summing to `r`, `Σ π = 1`: exchange `= ½(1 − Σ π_i T_ii / r)` |
| `selfLoops_two/three`, `selfLoops_cast` | `Σ mass167_i B₂[i,i] = 21`, `Σ mass167_i B₃[i,i] = 32` |
| `exchange_two` | **`exchange π B₂ 3 = 38/83`** |
| `exchange_three` | **`exchange π B₃ 4 = 75/166`** |
| `exchange_of_mixed`, `mixedExchange`, `mass_sq_sum`, `mixedExchange_eq` | a walk mixing in one step has exchange `½(1 − Σ π²)`; at 167 that is `3204/83²` |
| `mixed_two_classes` | `a + b = 1 ⇒ ½(1 − a² − b²) = ab`: with two classes the mixed exchange is `π_E π_D` |
| `cuspMat`, `cuspMat_apply`, `cuspMat_spec` | `cuspMat T`, the matrix of `x ↦ xT` on the degree-zero vectors in the basis `e_k − e_last` |
| `det_eq_mul_det_cuspMat` | rows of `A` summing to `s`: `det A = s · det (cuspMat A)` |
| `charpoly_eq_mul_cuspMat`, `cuspChar_eq_div` | rows summing to `r`: `charpoly T = (X − r)·charpoly (cuspMat T)`, so `charpoly T /ₘ (X − r) = charpoly (cuspMat T)` |
| `photon_cusp_congr` | rows summing to `r`, `m` in balance: `m_cusp (r − cuspMat T) = (Σ m)·(last row of T)` |
| `eisenstein_dvd` | **every integer `T` on the 15 classes with rows summing to `r` and in balance with `mass167`: `83 ∣ charpoly(cuspMat T)(r)`** |
| `E2, R2, E3, R3`, `det_of_cert`, `cert_two/three` | the triangular certificates |
| `det_cusp_two`, `det_cusp_three` | `det(3 − cuspMat B₂) = 90387`, `det(4 − cuspMat B₃) = 12961363` |
| `cuspChar_two/three`, `cusp_value_two/three` | `(charpoly B₂ /ₘ (X − 3))(3) = 90387`, `(charpoly B₃ /ₘ (X − 4))(4) = 12961363` |
| `cusp_two_83`, `cusp_three_83` | `90387 = 3²·11²·83`, `12961363 = 19·83·8219`, 83 divides each, `83²` neither |
| `eisenstein_dvd_two/three` | the general theorem at `B₂`, `B₃` |
| `orbitB_value` | `Q_b(3) = 8217 = 3²·11·83` |
| `cusp_two_eq_orbits` | `charpoly(cuspMat B₂)(3) = (3² + 3 − 1)·Q_b(3) = 11·8217` |
| `congrVec`, `eisenstein_congruence_three` | `w = 83e₀ − mass167` is in the cusp lattice of `EisensteinIndex`, `wB₃ − 4w = 83u` with `u` in it, and `w` is primitive at 83: the `T₃` case of `eisenstein_congruence167` |
| `side_by_side` | the rank-16 and level-167 rows below, as one theorem |

## The values

* **Exchange.** The definition used is `½ Σ_{i≠j} π_i B_ij/(q + 1)`, half the probability that one step of the walk
  `B_q/(q + 1)` changes class. It is exactly the generalisation of `RH.ExchangeCoupling`'s one-way exchange: with two
  classes it is `π_E b/N` (`exchange_two_classes`). At `q = 2`: **38/83** (the earlier reader's 38/83 is right). At
  `q = 3`: **75/166**. Through the self-loops: `½(1 − 21/(83·3))` and `½(1 − 32/(83·4))`.
* **Mixed value.** `½(1 − Σ π_i²) = 3204/83² ≈ 0.4651` (`3204 = 2²·3²·89`). The two exchanges, `0.4578` and `0.4518`, sit
  below it, as `0.2293` sits below `π_E π_D ≈ 0.2426` at rank 16.
* **Cusp.** `charpoly B₂ = (x − 3)(x² + x − 1)Q_b(x)` and `charpoly B₃ = (x − 4)(x² + x − 1)Q₃(x)` (PARI: `a.gp` in this folder). At
  `x = q + 1`: `det(3 − T₂ | cusp) = 11·8217 = 90387 = 3²·11²·83`, `det(4 − T₃ | cusp) = 19·682177 = 12961363 = 19·83·8219`
  (8219 prime). 83 sits once in each, in the orbit-b factor; the golden factor gives 11 and 19.
* **The thesis's 8217.** `8217 = Q_b(3)` is `det(3 − T₂)` on the 12 orbit-b modes, not on the whole cusp part: on the cusp
  part it is `11·8217`. As stated in the request ("8217 = det(3 − B₂ | cusp)") it is false; `8217 = 3²·11·83` is true.

## 691 and 83

| | rank 16 (`RH.ExchangeCoupling`) | level 167 (`RH.Exchange167`) |
|---|---|---|
| classes | 2 (`E8 ⊕ E8`, `D16⁺`), `π ∝ 1/|Aut|` | 15, `w = 2, 3, 1 (×13)`, `π_i = 6/(83 w_i)` |
| mass | `691/277667181515243520000` (`mass_rank16`) | `83/6` (`eichler_mass`) |
| reciprocity | `b m_E = c m_D` (`rank16_reciprocity`) | `B_ij w_j = B_ji w_i` (`reciprocity_two/three`) = the chirality (`chiral_iff`) |
| exchange, first prime | `115830·45/(691·32895)` at `p = 2` (`coupling16_two_691`) | `38/83` at `q = 2` (`exchange_two`) |
| exchange, second prime | `π_E π_D·7075840/7176640` at `p = 3` (`rank16_coupling_three`) | `75/166` at `q = 3` (`exchange_three`) |
| limit / mixed value | `π_E π_D = 115830/691²` (`piEpiD_eq_691`), proved to be the limit under Deligne (`coupling16_tendsto`) | `½(1 − Σπ²) = 3204/83²` (`mixedExchange_eq`); the limit is read, not proved |
| congruence | `691 ∣ (1+p+p²+p³)(1 + p¹¹ − τ(p))` given Ramanujan's `691 ∣ 1 + p¹¹ − τ(p)` (`gap_dvd_691`) | `83 ∣ det((q+1) − T_q ∣ cusp)` given rows summing to `q + 1` and balance with `mass167` (`eisenstein_dvd`) |
| at the first prime | `18225 + 12870 = 691·45` (`exchange_two_691`) | `90387 = 3²·11²·83` (`cusp_two_83`) |
| the number theory | Δ ≡ `E₁₂` (mod 691); Ribet | the Eisenstein ideal of `X₀(167)`, index `num((167 − 1)/12) = 83` (Mazur); `index167` |

At rank 16 there is one cusp form (Δ), so the gap itself is `≡ 0 (mod 691)`. At level 167 there are 14 cusp eigenvalues; the
product of the gaps `(q + 1) − a_f(q)` is `≡ 0 (mod 83)`, because some form is congruent to the Eisenstein series modulo a
prime over 83 (here: in the orbit-b Galois orbit). The proof of `eisenstein_dvd` is that congruence in coordinates: the
photon's cusp coordinates are an eigenvector of `T_q` for `q + 1` modulo `Σ mass167 = 83` (`photon_cusp_congr`).

## Proved, and read

Proved (kernel): everything in the theorem table, including the general facts (`det_eq_mul_det_cuspMat`,
`charpoly_eq_mul_cuspMat`, `chiral_iff`, `exchange_eq_selfLoops`, `photon_cusp_congr`, `eisenstein_dvd`) for all matrices
satisfying their hypotheses.

Read, not proved here:
* That `B167` and `B3_167` are Sage's `BrandtModule(167).hecke_matrix(2), (3)`: the tree's transcription. Here they are
  checked for row sums, reciprocity, commuting and against `RH.FillM8.c167`.
* The splitting `charpoly(cuspMat B₂) = (X² + X − 1)·Q_b` and `charpoly(cuspMat B₃) = (X² + X − 1)·Q₃` (PARI). Only the value
  identity `charpoly(cuspMat B₂)(3) = 11·Q_b(3)` is proved; the tree has the annihilation `(B − 3)(B² + B − 1)Q_b(B) = 0`
  only in the unbuilt `Vendor/Nov01/BrandtCharpoly.lean`.
* That the exchange tends to `3204/83²` as `q → ∞` (equidistribution of the Hecke walk, from the Eichler–Deligne bound):
  only `T₂` and `T₃` are in the tree. `exchange_of_mixed` proves the value for a walk that has mixed.
* That every `B_q(167)` has rows summing to `σ(q)` and is in balance with `mass167`, which is the hypothesis of
  `eisenstein_dvd` beyond `q = 2, 3`. Mazur's theorem itself (the Hecke algebra modulo the Eisenstein ideal is `ℤ/83`) is
  cited.
* The physics readings: chirality as the Wilson–Dirac structure, the matter phonon product. (The thesis's
  `83 = ord(19 mod 167)`, l.5461, is true by PARI's `znorder`; not in Lean.) What is proved is that the chiral entries are
  the reciprocity at the weight-2 and weight-3 classes.

Generators, moved from a session scratchpad on 2026-12-17: `cert.sage` (the certificates of `Exchange167`), `perm.sage`
(its relabelling), `a.gp` (the PARI charpoly splittings).
