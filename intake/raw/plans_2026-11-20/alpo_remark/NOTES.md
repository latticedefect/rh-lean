# remark.pdf against the routes (2026-11-20)

Tom: "https://alpo.ge/remark.pdf", "no look at our proofs routes and paths and see if it fits", "it's the icosian work is
Iwasawa towers".

## The source

Four pages, an announcement: a proof of RH and GRH found with Claude and formalized in Lean, the Lean at
`https://alpo.ge/lean.tar.gz.part01` … `part14` (about 239 MB; not read in this folder: its static audit and its top
layers are `plans_2026-11-20/alpo_links/`, and its closing step is wired by the sealed `AlpoClose`). The mathematics in the PDF is a
20-item timeline and footnote 3; nothing in it is precise enough to compile. What follows compares shapes: each item against
the doors of `dag/ROUTES.md` and the five open statements. Every door, with its family and the items that would feed it, is
in `scratch/doors_vs_remark.tsv` (rule-based on the hypotheses' Lean names, `scratch/classify.py`; the 53 doors no rule
placed were read and placed by hand).

## The five open statements

| open statement | its hypotheses / conclusion | against remark.pdf |
|---|---|---|
| `RH.Stitch.TransferStep.widen_core_ge_three` (live) | `3 ≤ n`, `PFLevel n`, `IsWindow (n+1) g`, `poleMoment g = 0` ⊢ `0 ≤ weilForm n g` | items 4 and 6 are positivity of the Weil functional too, but on indicators (`1_S`; `1_(0,1] + X^η·1_(0,1/X]`): not windows, not smooth, no pole-moment condition, no positivity at the level below. Same kind, different test class; no hypothesis matches |
| `RH.Golden.goldenRH` | `ζ(s)·L(χ₅, s) ≠ 0` for `Re s > 1/2` (Mathlib's `riemannZeta`, `DirichletCharacter.LFunction`) | item 20 ("GRH") contains it: RH with GRH for `χ₅`. Sealed doors `RH.Golden.zeta_ne_zero_of_goldenRH`, `RH.WiringAuto.door_69` take it to RH. The tarball's top statement, as `alpo_links/AlpoClose.lean` states it (`EveryCharacter`: `L(χ, s) ≠ 0` for every Dirichlet `χ` on `Re s > ½`, Mathlib objects), contains it: `χ₅` at modulus 5 with the leaf for `ζ`; that implication is not written in Lean. `ζ·L(χ₅) = ζ_{ℚ(√5)}`, the icosian field's zeta |
| `RH.NaturalHodgeWiring.windowRealisation_tower` | a window realisation on a tower of Brandt levels | false as frozen (refuted in the sealed DAG). A tower of levels, not of fields; nothing to compare |
| `RH.Thesis.CC.Skel.sonin_trace_identity`, `eps_form_bound` | Connes–Consani Theorems 7 and 11 | nothing in the remark on the prolate / Sonin side |

## The twenty items, each against the record

| item | what it says | in the record |
|---|---|---|
| 1 | Stepanov determinant | `plans_2026-11-01/hasse/`: Stepanov's method over `F_q` in Lean (`riemann_hypothesis_hec`, `stepanov_polynomial`, standard axioms). The record names why it did not transfer (`LIVE_PROOF.md`, the `door_debruijn` entry: for curves `N_k` is a nonnegative count bounded by Stepanov; `λ_n` is not a count); GAP_QUEUE item 13, "a characteristic-0 Stepanov count", was queued and never launched. The remark's new idea is that gap: multiplicity over `ℤ` from iterated theta lifts (item 8) |
| 2 | `D^p ≡ 0` on a CM curve, `p`-divisibility of `D^a θ(0)/Ω^a` | nothing (no Chowla–Selberg periods; CM points only in `jitterbug_heegner`) |
| 3 | `qN = M^k + R`, the path quadric `x₁x₂ + ⋯ + x_{k−1}x_k`, Gauss sums, `θ` on covers of `GL₂`, `GL₅` | nothing; Weil for curves is sealed (`RH.P2M.WeilConjectures.weil_conjectures_curves`), the iterated-Parseval proof of footnote 3 is not in the record |
| 4 | `W(1_S) ≥ 0` via a determinant; bootstrap | positivity family (274 doors), `RH.OneSided.riemannHypothesis_of_bddBelow`; the bootstrap is the fold family (30 doors: `FoldStepChase.ZeroFreeAbove`, `FoldStepAt`, rungs) |
| 5 | the reader `E(X) = Σ_{n≤X} Λ(n)(X/n − 1)₊ − X log X + (1+γ)X` | one-sided family (29 doors); `RH.OneSided.riemannHypothesis_of_oneSided_riesz` is for `k`-fold integrals of `Σ(Λ − 1)`. `E(X)` itself (weights `Λ(n)/n`, multiplier `1/(s(s−1))`) now has its door, `RemarkReader.lean` (section below). Quick test `scratch/riesz_check`: the formula as parsed is right (`\|E − log 2π\|/√X ≤ 0.0227` to `10⁷`, RH bound `0.0462`; control with `1` for `1+γ`: `−1825`) |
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

## The door for item 5's reader (`RemarkReader.lean`)

Tom: "Yes, build it". Compiled with `lake env lean intake/raw/plans_2026-11-20/alpo_remark/RemarkReader.lean` against the
built `Theorems/` (sealed statements only: `RH.OneSided.zetaReg_ne_zero_of_oneSided_general`, `tail_primitive`,
`locallyIntegrableOn_of_bound`, `RH.Collab.Mellin` Abel summation and `zetaReg` facts, V305's `tailFun` lemmas,
`RH.riemann_hypothesis_of_zeta_ne_zero`); no errors, no warnings; `RemarkReader.out`:
`[propext, Classical.choice, Quot.sound]` for all three.

| statement | what it says |
|---|---|
| `remarkErr x` | `Σ_{n ≤ x} Λ(n)(x/n − 1) − x log x + (1 + γ)x` (Mathlib's `Real.eulerMascheroniConstant`) |
| `remark_rel` | for `Re s > 4`, `s · zetaReg(s) · ∫₁^∞ x^(−s−½)(E(x)/√x) dx = zetaSing(s) · zetaReg′(s) + remarkE(s) · zetaReg(s)` |
| `zeta_ne_zero_of_oneSided_remark_exponent` | one sign `σ`, one `e > 0`, `σ · E(x) ≤ C x^(½+e)` for `x ≥ X0` ⇒ `ζ(s) ≠ 0` for `Re s > ½ + e` (item 6's "no zero right of `1 − η`" with `e = ½ − η`) |
| `riemannHypothesis_of_oneSided_remark` | the same bound at every `e > 0` ⇒ `RiemannHypothesis` |

How. The transform is `L(Λ, s)/(s(s−1)) − 1/(s−1)² + (1+γ)/(s−1)` (two Abel summations: `Σ Λ(n)/n` read at `s − 1`,
`Σ Λ(n)` at `s`; the log term through `tail_primitive` with `log x = ∫₁^x dt/t`). The weight's multiplier has a pole at `1`
that the constant `1 + γ` cancels, so `D = s(s−1)` would vanish at the real point `1`; the relation is taken with `D = s`,
`N = −zetaSing` and `E = dslope((1+γ)z − 1 − zetaReg′ z) 1`, entire because `zetaReg′(1) = γ` (`deriv_zetaReg_one`, from
Mathlib's `tendsto_riemannZeta_sub_one_div`). At a zero of `ζ` off `1`, `zetaSing = −1/(s − 1) ≠ 0`, so the general door's
multiplier condition holds wherever it is used.

What it is not: a bound on `E`. The open input, one sign of `E(X) ≤ C X^{½+e}` at every `e`, is RH-strength (RH gives it;
not in Lean). Intake only, not sealed; `dag/backlog.tsv` row; `dag/STATE.md` one-sided row.

## Their spine against our record (Tom: "keep mapping", "may not be named blocks, windows and l functions")

Theirs read from the alpo.ge tree's statement files (`Formalism/Statement{,OC,CM,FL,U}.lean`, `DefsOC.lean`,
`CharacterBoxes/MainConclusion.lean`, `ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean`, `GradedWeylDivisibility/*`,
`TorsionBlocks/SelmerWindowSums.lean`); nothing of theirs built or imported. Ours from two read-only searches of the record
(our Lean; notes, `new-physics`, FLT material). `RemarkReader` and the sealed `GzDoor` (`Vendor/Whole/Nov20/GzDoor.lean`,
another session, same `Gz`) are two proofs of the same door.

| layer | theirs | ours |
|---|---|---|
| 1. analytic end | `ZetaLandau(Eps)`: one sign of `Gz` ⇒ `ζ ≠ 0` right of `θ`; `RHofG`, `LandauStep` for `ζ·L(χ)`; `FamilyLandauC(W3)` for `Gz − Σ c_i G_{χ_i}`; `MellinSgen` (Mellin of `Σ a(n)(x/n−1)` for any `a ≤ KΛ`); `LandauEq`; `Gzbar` and its sample/Riemann-sum approximations | `GzDoor` (sealed), `RemarkReader` (intake); `landau_core`, `landau_core_Z`, `ne_zero_of_oneSided_general_Z`, Seth's `nonnegative_mellin_integrable_of_entire_relation`; `GenDoor`, `QiDoor`/`QiCriterion` (χ₋₄), `ECriterion` (χ₋₃), `GoldenChain`/`GoldenDoor` (χ₅); `DilationDoor` (`dilAvg` over `u ∈ [1, w]`), `ChiGen` (`psiGen`, `transform_psiGen`, `partS`). Gap: `MellinSgen` for general `a` (we have `Λ`, `Λ − 1`, real twists); `ForcedSumIdentity` |
| 2. forced sums | `ForcedSumCM`: for a prime `l` and a CM type `Φ` of `ℚ(ζ_l)`, `b·Sz(a/b) = W(Φ) + W(Φ*) + R`, `0 ≤ R ≤` small; `ForcedSumIdentity`; `TwoTypes`, `HalfTypes`; `WeightedVonMangoldtSumInClasses` | none abstract. Residue classes: `WeakPNT_character`, `WeakPNT_AP` (PNT+ copy in `intake/raw/thesis_rh/lean_rh_final/PrimeNumberTheoremAnd/Wiener.lean`: `Λ` on a class is `(1/φ(q)) Σ_χ χ̄(a)(−L′/L)`); `LSeries_vonMangoldt_one_add_char` (`Vendor/Whole/Nov08/KnotsPrimes.lean`). CM types: one concrete, `place24` of `ℚ(ζ₂₄)` (`lattice_collab/.../Cayley24.lean`) |
| 3. the sign | point counts of CM motives of type `Φ` are `≥ 0`; multiplicity from theta lifts | Gauss/Jacobi: `gauss_cube`, `jacobi_norm_sq`, `motive_roots_on_circle` (`openai_bridge/lean/OAI/Bridge/MotiveLocal.lean`: the cubic CM motive, roots on the circle); Klein/Bolza counts and their Hasse–Weil checks; `riemann_hypothesis_hec`; `weil_stepanov` (P2M); `StepanovM5`; `pointCount_nonneg` (`GrossKeatingHeight`); Weil conjectures for curves (P2M); étale-cohomology Weil forms (`intake/raw/axiommath_weil`). Multiplicity, fixed not growing (Tom: "don't we have half steps"): the half-step averages vanish up to a spin, the design strength of the unit group: Hurwitz half steps zero up to spin `5/2` (`ym_gap_newer/HalfStepOperators.lean`, `HalfStepLetters.lean`), icosian half steps zero up to spin `11/2` (`new-physics/ym_gap/YMGap/IcosianOperators.lean`, `design`) |
| 4. size of the count | `VWin`; `TorsLenLe`: torsion lengths of Bloch–Kato Selmer groups of Tate twists over the 2-power cyclotomic tower | none. Nearest: mod-`ℓ` Galois representations on `E[ℓ]` (`RH.Wiring`); `GaloisRepAdic` (`prove2me_fetch/GaloisRep`); torsion-cardinality statements (`prove2me_fetch/TateModule`, `sorry`); étale/Galois cohomology comparison and Kummer theory (`axiommath_weil`); icosian `ℤ₅`-tower in Sage |
| 5. divisibility | `GradedWeylDivisibility`: Weyl and dual Weyl modules of `GL_r` over `ℤ`, bideterminants, Fischer pairing | none; a Fischer inner product in 24 variables only (`SpherePacking/.../Fischer.lean`) |
| 6. theta lifts | `TLiftK` (unitary dual pairs over a CM field), Siegel mass, seesaw, Rallis | Eichler mass at 41, 83, 167 (`PackingMass`); quaternion orders (`Vendor/FLT`, `MaximalLam1`); icosian group; `Θ_{E₈} = E₄`. The half steps are the theta-type lift of a definite quaternion algebra, one step, by the kernel: Hurwitz quaternions of norm `p` on `Sym^n` act from spin 3 as Hecke operators with the eigenvalues of the level-2 newforms (`HalfStepOperators`, `HalfStepLetters`: `heckeTr n p = 24·a_p`); icosian quaternions of norm `π` at spin 6 act by `t_π` with Ramanujan checked (`IcosianOperators`: `hecke_two`, `hecke_sqrt5`, `hecke_eleven`). No iterated lift; `openai_bridge/.../Metaplectic.lean` is `axiom`s with `True` placeholders |
| 7. published inputs | about 80 (`OpenLiteratureStatements`: Caraiani, local Langlands, Bhatt–Scholze, Bloch–Kato, Clozel purity, Deligne–Ribet, Chebotarev, CM main theorem, doubling method, …) | Mathlib's Dirichlet `L` basics; Weil conjectures for curves (P2M) |

The first gap is layer 2. With the residue-class formula, `W(l, Φ)` is a fixed combination of the twisted readers over the
characters mod `l`, i.e. their `famComb`, which our layer-1 doors already take; the elementary parts of `ForcedSumCM`
(`ForcedSumIdentity`, `TwoTypes`, `HalfTypes`, `0 ≤ R`) are provable here.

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

- the Lean tarball, in this folder (read statically in `plans_2026-11-20/alpo_links/`);
- of the record: `dag/viewer/` data, `dag/triage/`, `dag/INVENTORY.md` beyond a search, `LIVE_PROOF.md` beyond its Stepanov,
  icosian and Bost lines; the families are rule-based, so a door's family is a reading of its hypothesis names, not of its
  proof.

## Layer 3, the sign: which side theirs is, and what ours is (2026-11-20)

Tom: "Yes, map the sign", then "the goal is to prove it in our framework with a elegant mechanism we have". Two Opus agents read,
one their tree as text (`scratch/sign_side.md`, file:line throughout; nothing built or run), one our record from Lean
(`scratch/ours_vs_one_type.md`). Their notes are reports; the Lean cited is what counts.

Theirs (`sign_side.md`):
- The first inequality on a prime sum on their path is an **upper** bound, `ch_top`: `ASK ≤ Main + error`, with
  `ASK = Σ over inert p of 2 log p · Σ_i (a/p^i − w)⁺`: only prime powers whose Frobenius lies outside an index-2 subgroup, the
  primes inert in `ℚ(√−d)`. It comes from divisibility: nonnegative gains and module lengths at the inert places, held under the
  height of a nonzero auxiliary section. A proved identity turns `ASK − MAIN` into twisted Riesz sums with `Gz` at a plus
  sign, so it lands on an upper bound of `Gm = Gz + Σ_χ (3o + 1)⁻¹ Re gChi`, and a windowed Landau lemma (the bound asked only
  on windows `[Y, Y^{3/2}]`) gives no zero right of the line.
- `ForcedSumCM` and `ForcedSumIdentity` are stated and never proved or applied; no statement of theirs bounds one CM type
  alone. The host on the path has two primes (`q ≡ 3 (8)`, `d ≡ 7 (16)`, `q ∣ d + 1`), not the triquadratic one.
- The multiplicity at an inert prime is a field `gain` with `0 ≤ gain ≤ 4|TT| a/p`; "Stepanov" occurs nowhere in the tree.
- Not read by the agent: the proofs of the windowed Landau lemma, `colour_balance`, the `link_*` lemmas, the Ш bounds, `TLiftK`.

Ours (`ours_vs_one_type.md`, and what was built from it):
- Their `ASK` is our swap comb: the sealed sheet identity `RH.Connect.SheetIdentity`,
  `weilFormK = 2·weilForm − 2·poleMoment² + flipFormChi + log 4·mass + 2·swapComb`, `swapComb` the primes that do not split in
  `ℚ(i)` with weight `1 − χ₋₄(n)`. Only the flip term has a proved sign (`flipFormChi_nonneg`); the swap comb has none
  (`autocorr` takes both signs). The door is `riemannHypothesis_of_sheetExcess`, equivalent to `PFLevel`.
- No door of ours takes a one-sided bound on one CM type, or on one odd character without `ζ`. The latch doors ask their
  convergence as a limit but their proofs use only that the limit is `≥ 0`.
- The join of the inert primes to the Brandt modules level by level, the Hecke-2 trace as a count of coins at the level, and
  the landing on `GzDoor` are `plans_2026-11-20/level_join/` (`LevelJoin.lean`, `HeckeTwoTrace.lean`); the one-type test is
  `plans_2026-11-20/forced_sums/NOTES.md`. The same join in the Riesz weight with the coins and letters, and its fluctuation
  to `10⁷`, is `plans_2026-11-20/latch_levels/`.
- So the map's row 3 reads: their sign is an upper bound on the tails count of a CM field, from divisibility at the inert
  primes; ours has the same tails count as an identity over the Brandt levels, and no inequality for it yet.
