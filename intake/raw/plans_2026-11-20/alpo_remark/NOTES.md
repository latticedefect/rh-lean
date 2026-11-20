# remark.pdf against the routes (2026-11-20)

Tom: "https://alpo.ge/remark.pdf", "no look at our proofs routes and paths and see if it fits", "it's the icosian work is
Iwasawa towers".

## The source

Four pages, an announcement: a proof of RH and GRH found with Claude and formalized in Lean, the Lean at
`https://alpo.ge/lean.tar.gz.part01` … `part14` (about 239 MB; not downloaded, not read). The mathematics in the PDF is a
20-item timeline and footnote 3; nothing in it is precise enough to compile. What follows compares shapes: each item against
the doors of `dag/ROUTES.md` and the five open statements. Every door, with its family and the items that would feed it, is
in `scratch/doors_vs_remark.tsv` (rule-based on the hypotheses' Lean names, `scratch/classify.py`; the 53 doors no rule
placed were read and placed by hand).

## The five open statements

| open statement | its hypotheses / conclusion | against remark.pdf |
|---|---|---|
| `RH.Stitch.TransferStep.widen_core_ge_three` (live) | `3 ≤ n`, `PFLevel n`, `IsWindow (n+1) g`, `poleMoment g = 0` ⊢ `0 ≤ weilForm n g` | items 4 and 6 are positivity of the Weil functional too, but on indicators (`1_S`; `1_(0,1] + X^η·1_(0,1/X]`): not windows, not smooth, no pole-moment condition, no positivity at the level below. Same kind, different test class; no hypothesis matches |
| `RH.Golden.goldenRH` | `ζ(s)·L(χ₅, s) ≠ 0` for `Re s > 1/2` (Mathlib's `riemannZeta`, `DirichletCharacter.LFunction`) | item 20 ("GRH") contains it: RH with GRH for `χ₅`. Sealed doors `RH.Golden.zeta_ne_zero_of_goldenRH`, `RH.WiringAuto.door_69` take it to RH. If the tarball's final theorem is GRH for Mathlib's Dirichlet `L`-functions, this closes by application. `ζ·L(χ₅) = ζ_{ℚ(√5)}`, the icosian field's zeta |
| `RH.NaturalHodgeWiring.windowRealisation_tower` | a window realisation on a tower of Brandt levels | false as frozen (refuted in the sealed DAG). A tower of levels, not of fields; nothing to compare |
| `RH.Thesis.CC.Skel.sonin_trace_identity`, `eps_form_bound` | Connes–Consani Theorems 7 and 11 | nothing in the remark on the prolate / Sonin side |

## The twenty items, each against the record

| item | what it says | in the record |
|---|---|---|
| 1 | Stepanov determinant | `plans_2026-11-01/hasse/`: Stepanov's method over `F_q` in Lean (`riemann_hypothesis_hec`, `stepanov_polynomial`, standard axioms). The record names why it did not transfer (`LIVE_PROOF.md`, the `door_debruijn` entry: for curves `N_k` is a nonnegative count bounded by Stepanov; `λ_n` is not a count); GAP_QUEUE item 13, "a characteristic-0 Stepanov count", was queued and never launched. The remark's new idea is that gap: multiplicity over `ℤ` from iterated theta lifts (item 8) |
| 2 | `D^p ≡ 0` on a CM curve, `p`-divisibility of `D^a θ(0)/Ω^a` | nothing (no Chowla–Selberg periods; CM points only in `jitterbug_heegner`) |
| 3 | `qN = M^k + R`, the path quadric `x₁x₂ + ⋯ + x_{k−1}x_k`, Gauss sums, `θ` on covers of `GL₂`, `GL₅` | nothing; Weil for curves is sealed (`RH.P2M.WeilConjectures.weil_conjectures_curves`), the iterated-Parseval proof of footnote 3 is not in the record |
| 4 | `W(1_S) ≥ 0` via a determinant; bootstrap | positivity family (274 doors), `RH.OneSided.riemannHypothesis_of_bddBelow`; the bootstrap is the fold family (30 doors: `FoldStepChase.ZeroFreeAbove`, `FoldStepAt`, rungs) |
| 5 | the reader `E(X) = Σ_{n≤X} Λ(n)(X/n − 1)₊ − X log X + (1+γ)X` | one-sided family (29 doors); `RH.OneSided.riemannHypothesis_of_oneSided_riesz` is for `k`-fold integrals of `Σ(Λ − 1)`. `E(X)` itself (weights `Λ(n)/n`, multiplier `1/(s(s−1))`) has no door; `zetaReg_ne_zero_of_oneSided_general` (intake, `one_sided_riesz/`) is the form that would take it. Quick test `scratch/riesz_check`: the formula as parsed is right (`\|E − log 2π\|/√X ≤ 0.0227` to `10⁷`, RH bound `0.0462`; control with `1` for `1+γ`: `−1825`) |
| 6 | `W(1_(0,1] + X^η·1_(0,1/X]) ≥ 0` gives no zeros right of `1 − η` | `RH.OneSided.zeta_ne_zero_of_statPos_pair` (positivity of `u + v_T` gives one side of the far pairing, `neg_weilSB_le_of_statPos`), `zeta_ne_zero_of_oneSided_far_self` (one sign, growth `x^e` ⇒ `ζ ≠ 0` on `Re s > ½ + e`), `zeta_ne_zero_of_oneSided_exponent`. Their pieces are indicators at scales `1` and `1/X` with weight `X^η`; ours are smooth pieces of length `≤ 1/8` at distance `log x` |
| 7 | determinants for `W`'s containing GGP periods | nothing (no GGP or Bessel periods); the record's determinants for `W` are numeric certificates (`Block4`, magic certificates) |
| 8 | iterated theta lifts `U(X₀) → ⋯ → U(X_m)` between totally definite unitary groups, `m ≈ √X` | one lift, no chain: the icosian ring's Hilbert theta series (`golden_icosian/` L11–L13); Brandt matrices of definite quaternion orders (`brandt_tower/`, `icosian_167`); lattice theta doors (`E8Lines`, which is the icosian ring, `D4Lines`, `D2Lines`: `RH.WiringPass.riemannHypothesis_of_e8Lines_explicit`, `d4`, `d2`, `RH.WiringAuto.door_293`–`295`) |
| 9 | norms of the lifts, divisibility via Chowla–Selberg, Weyl, Siegel mass | the Eichler mass of the icosian order, `1/60 = \|ζ_K(−1)\|/2` (`golden_icosian/` L10); no Chowla–Selberg |
| 10 | lower bound on the divisibility of the `m`-fold lift | nothing |
| 11 | Iwasawa tower, by analogy with `F_{q^n}/F_q` | the icosian work (Tom; next section). The `F_{q^k}` argument itself is a door: `RH.Bootstrap.Winding.riemannHypothesis_of_winding_bound` (per zero `ρ`, a prime `ℓ` with `\|(ℓ^ρ)^k + (ℓ^{1−ρ})^k\| ≤ C·ℓ^{k/2}` for every `k`: Weil's tower argument with `ℓ^ρ` as Frobenius), `power_levels_hecke`, `RH.Bootstrap.Kerr.riemannHypothesis_of_zeros_in_kerr_range` (`k = 1`, the Hasse interval), `RH.KerrModeMap.Wire.riemannHypothesis_of_hecke_bound`, `RH.WiringPass.riemannHypothesis_of_prime_power_levels` (11 doors in all) |
| 12 | seesaw: the period of the iterated lift is a Bessel period independent of the Hecke characters (Rallis) | `golden_icosian/` L13–L14: the diagonal restriction `Θ_𝕀(z, z) = E₄` is a seesaw-type identity and it drops `χ₅` ("the restriction does not transport the `L`-function"), the record's one period that forgets the character. No Rallis inner product |
| 13 | Bost's slope inequality | Arakelov family (25 doors: `WeilRR`, `WeilRRQ`, Hodge realisations, Gross–Keating heights, `Spec ℤ` cohomology); the record's "Bost" is Bost–Connes, a different Bost |
| 14 | the cost of each lift (stop at `2/3`); transfer a constant to a function field | nothing |
| 15 | an integral structure across Hecke characters (a "gcd") | the other-field family (24 doors: `PFLevelK`, `PFLevelE`, `regularizedL`, the jitterbug spectra) joins `ζ` with one character each; none averages over characters |
| 16 | relative trace formula, projected Poincaré series | nothing |
| 17 | classes in `H¹(o_E[1/ℓ], ℚ_ℓ/ℤ_ℓ(−e))`, a weakened Vandiver; footnote 6: `K`-groups, Lichtenbaum | nothing before this folder; quick test `scratch/icosian_tower` (next section) |
| 18 | covolumes, theta index, congruences between lifts and forms | covolume = Eichler mass (icosian `1/60`); congruences: the Eisenstein congruence vectors (`RH.FillM8.BrandtCert.Eisenstein.rh_of_congruence_banach`) |
| 19 | the choice of tower, by Behrend | nothing |
| 20 | GRH | `goldenRH` (open), the GRH-input doors (24), the six doors whose hypothesis is RH itself |

## The icosian work as the Iwasawa tower (Tom)

`H = (−1,−1)_{ℚ(√5)}` with the icosian ring `𝕀` as maximal order: class number one, mass `1/60`. `H` is unramified at every
finite place, so for every totally real `K ⊇ ℚ(√5)` of even degree `H ⊗ K` is ramified exactly at the infinite places, i.e.
totally definite. The cyclotomic `ℤ₅`-extension `K_n = ℚ(√5)·ℚ_n` (`ℚ_n ⊂ ℚ(ζ_{5^{n+1}})`, `[K_n : ℚ] = 2·5^n`) is such a
tower, and `ℚ(√5) ⊂ ℚ(ζ₅)` is its base. So the icosian algebra gives a tower of totally definite quaternion algebras over an
Iwasawa tower: the shape of items 8, 9, 11, 18 (definite groups, Siegel mass, covolumes, tower). The covolume part of
Eichler's mass at layer `n` is `2^{1−d}|ζ_{K_n}(−1)|`. Birch–Tate (Lichtenbaum at `s = −1`, proved for abelian totally real
fields through the Main Conjecture; quoted, not checked here) gives `#K₂(O_{K_n}) = w₂(K_n)·|ζ_{K_n}(−1)|` with
`w₂(K_n) = 24·5^{n+1}`.

Quick test (`scratch/icosian_tower.sage`, Sage, `ζ_{K_n}(−1) = Π L(−1, θ)` over the `2·5^n` characters `θ` of `K_n`):

| `n` | `[K_n:ℚ]` | `ζ_{K_n}(−1)` | covolume `2^{1−d}\|ζ(−1)\|` | `w₂·\|ζ(−1)\|` (`#K₂` by Birch–Tate) | its 5-part |
|---|---|---|---|---|---|
| 0 | 2 | `1/30` | `1/60` (the icosian mass) | `4` | `1` |
| 1 | 10 | `2⁷·71·641/(3·5²)` | `45511/300` | `2¹⁰·71·641` | `1` |
| 2 | 50 | `2⁴⁷·71·101·641·11251·(three primes of 15, 18, 25 digits)/(3·5³)` | (a 68-digit numerator)`/1500` | `2⁵⁰·71·101·641·11251·…` | `1` |

`w₂·ζ(−1)` is an integer at every layer (a check on the characters). The 5-primary part of `K₂` is trivial through `n = 2`:
at `ℓ = 5`, `e = 2` there are no classes of item 17 to kill in these layers. The 2-part is `2^{[K_n:ℚ]}` at each layer.

What this is not: no theta lift, no chain of lifts, nothing in Lean; the class numbers `h_{K_n}` (needed for the full mass
above `n = 0`) are not computed.

## What fits

The remark's last steps are doors we have: a one-sided ("sign-only") bound on a smoothed prime sum gives a zero-free
half-plane by Landau (one-sided family, item 5); Weil positivity on a two-piece function gives one side of the far pairing
and a zero-free strip (item 6, `zeta_ne_zero_of_statPos_pair`, `zeta_ne_zero_of_oneSided_far_self`); the strip is lowered
step by step (item 4, fold family); and its conclusion, GRH, closes the open `goldenRH` by application (item 20). Its
`F_{q^n}/F_q` analogy is the `Winding` door's shape (item 11), and its bottom layer is the icosian field: mass `1/60`, one
Hilbert theta lift, a seesaw that drops `χ₅` (items 8, 9, 12, 18). What produces the one-sided bound, multiplicity over `ℤ`
from about `√X` iterated theta lifts (items 1, 2, 3, 7, 8, 10, 14, 16, 17, 19), has nothing in the record but Stepanov over
`F_q` and the gap the record wrote down; it exists only in the tarball. Nothing in the remark meets the live path's open
statement on its own hypotheses.

## Door families (count; per door in `scratch/doors_vs_remark.tsv`)

| family | doors | remark items |
|---|---|---|
| Weil-form positivity on windows (live-path family) | 274 | 4, 6, 7 |
| Brandt / Hecke / Ramanujan (definite theta lifts) | 45 | 8, 9, 18 |
| Lee–Yang / de Bruijn / Li / Ruelle | 42 | none |
| zero-free region or zero location stated directly | 38 | 6, then 4 |
| fold rungs / zero-free abscissa (bootstrap) | 30 | 4, 6 |
| one-sided reader (Landau) | 29 | 5, 6 |
| Arakelov / Riemann–Roch / Hodge count | 25 | 13 |
| other field's Weil form (GRH input) | 24 | 15, 20 |
| Connes–van Suijlekom / prolate | 16 | 4, 6 |
| golden field (the icosian layer) | 13 | 8, 9, 11, 19 |
| vacuous (hypothesis false as stated) | 12 | — |
| per-zero Hecke / power levels (the `F_{q^k}` tower) | 11 | 11, 19 |
| operator / spectral | 8 | none |
| lattice theta (`E₈` = the icosian ring, `D₄`, `D₂`) | 6 | 8 |
| hypothesis is RH itself | 6 | 20 |
| Mellin reader, two-sided | 3 | 5 |
| Euler product on `Re s > 1/2` | 3 | none |
| zero counting | 1 | none |
| the root (rests on `widen_core_ge_three`) | 1 | — |

## Not read

- the Lean tarball (14 parts, about 239 MB, not downloaded);
- of the record: `dag/viewer/` data, `dag/triage/`, `dag/INVENTORY.md` beyond a search, `LIVE_PROOF.md` beyond its Stepanov,
  icosian and Bost lines; the families are rule-based, so a door's family is a reading of its hypothesis names, not of its
  proof.
