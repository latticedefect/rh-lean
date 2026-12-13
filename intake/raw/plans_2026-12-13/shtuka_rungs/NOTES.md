# shtuka_rungs — the fold rungs on the record's shtuka

Tom, 2026-12-13: "wire it together on our stucka". `ShtukaRungs.lean` (`RH.ShtukaRungs`, 11 theorems, standard axioms,
`ShtukaRungs.out`) joins this session's doubling chain (`plans_2026-12-12/openai_erh`, `RH.OpenAIERH.Tensor`) to the
record's shtuka (`plans_2026-12-12/glued_genus`, `RH.GluedGenus.ssGenus`). Build: `sh intake/raw/plans_2026-12-13/shtuka_rungs/build.sh`
after the two folders' own scripts (13 s here; it compiles glued_genus's `SSGenus` and `MyersPerry` as modules into
`.lake/shtuka_rungs_scratch/`, which that folder's script does not do).

## The structure

The shtuka here is `ssGenus p κ 1`: the supersingular places of the modular function field of level one over the residue
field `κ` of `ℚ̄` at `p`. Its gluing at `p` is Frobenius on the places; at `ℓ ≠ p` it is the supersingular
`ℓ`-correspondence, a half-step family with `q = ℓ`: every place has `ℓ + 1` neighbours, and the FLT tree's statements
give Ramanujan (`ramanujan_ssGenus`). The rung `D = q + 1` is the Kerr hole of mass `M = D/4` and spin `a = √(D − 1)/2`,
with horizons `r₋ = ½`, `r₊ = (D − 1)/2`.

1. **The photon is the rung.** The horizon equation `r² − 2Mr + a² = 0`, doubled (`x = 2r`), is `x² − Dx + (D − 1) = 0`.
   At `D = q + 1` this is `X² − (q + 1)X + q`, the Hecke polynomial of the photon (the constant vector, Hecke value
   `q + 1 = 4M`). Its roots are the doubled horizons `{1, q}`: the photon's Satake pair is the hole's horizon pair
   (`photon_hecke_poly`).
2. **Ramanujan is the spin circle.** A photon-free eigenvalue `λ` has Hecke polynomial `X² − λX + q`, the doubled horizon
   equation of the hole with `M = λ/4` and the same spin. Under Ramanujan `|λ| ≤ 2√q`, so `M ≤ a`: the roots are
   `α, ᾱ` with `|α| = √q = 2a`, on the circle that the rung's inversion `r ↦ a²/r` (doubled: `x ↦ q/x`) fixes, and
   there the inversion is complex conjugation (`ᾱ = q/α`). Writing `α = q^s` gives `Re s = ½ = r₋`
   (`cusp_on_spin_circle`). The touch `|λ| = 2√q` is the extremal hole `M = a`; the record's `HeckeTouch` already has the
   photon at `2√q cosh(touch)` and the cusps at real angles `2√q cos θ` (`cusp_real_angle`, applied here).
3. **On the shtuka** (`shtuka_rungs`): at `p` the gluing is Frobenius (`heckeAt_ssGenus_self`) and the Verschiebung undoes
   Frobenius on every place (`verOnPlacesGeomLevel_frobOnPlacesGeomLevel`: the inversion on the places); at every
   `ℓ ≠ p` the photon is rung `ℓ + 1` and every photon-free eigenvector's roots are on the spin circle of rung `ℓ + 1`
   at `Re s = ½` (`ramanujan_ssGenus` then `cusp_on_spin_circle`).
4. **Mersenne rungs** (`mersenne_rung`): at `q = 2^m − 1` prime (3, 7, 31) the photon's value `2^m` is the number of
   points of the `m`-bit code, the scalar of the code transform squared (`walsh_walsh_frob`), and the order of the
   nonsplit torus of `PSL(2, F_q)` doubled by the involution that inverts it (`frob_inversion_doubles`). So at
   `ℓ = 3, 7, 31` the shtuka's photon counts the code points of rungs 4, 8, 32.
5. **The genus photon as horizon ladders** (`photon_ladders_horizons`): the photon parameter `[2n − 1] ⊕ [1]` of the even
   unimodular genus of rank `2n` is `[2r₊] ⊕ [2r₋]` of rung `2n`, centred at `r₊ − r₋ = rotationPlanes (2n) = n − 1`.
   This is a second reading of the rung: on the rank-`D` genus the doubled horizons are ladder lengths; on the shtuka
   at `ℓ` they are Satake roots.
6. **E8 and rank 32 on the genus.** `e8_rung_on_genus`: `GlobalHolonomy rank8`; its class is Construction A of the 3-bit
   code (`constructionA_e8`: Cartan form of E8, determinant 1), the rank is the code's size and the code transform
   squared; rung 8 has doubled horizons `7, 1`; the photon `e8Neighbours p` is `p³(tr[7] + tr[1])` at `√p`.
   `rank32_rung_on_genus`: Construction A of `RM(2, 5)` (doubling side) and `QR(31)` (on `P¹(F₃₁)`, Frobenius side) are
   even unimodular of rank 32 and not isometric: two classes of the rank-32 genus; rung 32, photon `[31] ⊕ [1]` at 15.
7. **The inner horizon on both sides** (`half_on_both_sides`): `r₋ = ½` of every rung is `Re s` of the shtuka's cusp
   roots and, under `CriticalLine`, of every strip zero of every Dedekind zeta function.

## What each door applies and still needs

| door | applies | open input |
|---|---|---|
| `photon_hecke_poly` | `HeckeTouch.photon_eigen`, `rung_frobenius` | none |
| `cusp_on_spin_circle` | `HeckeTouch.cusp_real_angle`, `satake_facts` | `F.Ramanujan` (hypothesis) |
| `shtuka_rungs` | `heckeAt_ssGenus_self`, `verOnPlacesGeomLevel_frobOnPlacesGeomLevel`, `ramanujan_ssGenus`, the two above | the 19 FLT statements `ramanujan_ssGenus` takes |
| `mersenne_rung` | `photon_eigen`, `walsh_walsh_frob`, `rung_frobenius`, `frob_inversion_doubles`, `card_cube` | none (`q = 2^m − 1` prime is a hypothesis) |
| `photon_ladders_horizons` | `rung_horizons`, `rotationPlanes_two_mul`, `photon_centre_rotationPlanes` | none |
| `e8_rung_on_genus` | `globalHolonomy_rank8`, `constructionA_e8`, `walsh_walsh_frob`, `photon_centre_sqrt`, `photonEigen_four` | none |
| `rank32_rung_on_genus` | `rm_lattice`, `qr_lattice`, `rank32_lattices_not_isometric`, `photon_centre_rotationPlanes` | none |
| `half_on_both_sides` | `rung_horizons`, `cusp_on_spin_circle` | `CriticalLine` (OpenAI's ERH; on our pin three of its four inputs are proved, `GainLowerBound` is open, `openai_erh/port/NOTES.md`) |

## Limits

- The Kerr reading is an identity of polynomials (horizon equation doubled = Hecke polynomial); no geometric statement
  about black holes is proved.
- `shtuka_rungs` is at level one and over the residue field of `ℚ̄` at `p`, as `ramanujan_ssGenus` is.
- The quaternion route (`ShtukaJoin.frob_eq_heckeAt_brandtGenus`, `HeckeJoin`) is not used: `ssGenus` needs no Brandt
  dictionary and no (G).
- Rank 32: no `GluedGenus` of rank 32 exists in the record; the two code lattices are two classes, not the genus (which
  has far more classes; cited, not checked).
- Not read for this pass: glued_genus's `UnitaryTransfer`, `SignChoice`, `Rank16Count` beyond their headers.

## Record read before writing

`glued_genus`: `GluedGenus`, `BrandtGenus`, `ShtukaJoin`, `SSGenus`, `E8Holonomy`, `Ladder`, `MyersPerry`, `Designs`,
`GenusHalfStep` (head), `NODES.md`; `hecke_touch/HeckeTouch.lean` (the photon at the touch and the cusp angles, which
`cusp_on_spin_circle` extends to the roots); `kerr_complex_time/KerrComplexTime.lean` (`foldKerr_horizons` is the same
statement as `DoublingChain.rung_horizons`); the FLT tree's `ssFrobMatrixC` and `Def_ModularCurve_CharLFrobeniusGeomLevel`
(Frobenius and Verschiebung on places).

# The shtuka at every dimension — `ShtukaFamily.lean`

Tom (relayed by the top session, 2026-12-13): "can you change the shutka at every dimension", "and show it a one object that
changed based on dimension e.g. gravity compression", and the mass gap at every dimension ("Yes, add it").
`ShtukaFamily.lean` (`RH.ShtukaFamily`, 42 theorems, all `[propext, Classical.choice, Quot.sound]` or less, no `sorry`,
`ShtukaFamily.out`). It imports `E8Holonomy`, `UnitaryTransfer` (glued_genus) and `Rank16Holonomy`, `Rank16MassGap`
(rank16_holonomy) and was checked against their built modules (`.lake/glued_genus_scratch`, `.lake/von_koch_scratch`).
Its place in the tree is `Vendor/Whole/Dec13/ShtukaRungs/ShtukaFamily.lean`, after those eight modules are moved there
(CLAUDE.md, raw into the tree).

## The one object

`Shtuka k`: a glued genus of rank `8k`, with at least one class, in which every class has `photonCount (8k) p`
neighbours at every prime `p` (Kneser's count, the one hypothesis of the structure). `shtukaOne` is `rank8`; `shtukaTwo`
is `rank16 nbrOdd`, whose Kneser count at odd `p` comes from the Chenevier–Lannes spectrum (`CLSpectrum`) and at 2 from
the measured table.

- **The count, proved.** `photonCount n p = 1 + p + ⋯ + p^{n−2} + p^{n/2−1}`. Over every finite field with `q` elements,
  `F^{m+1} ⊕ F^{m+1}` with `Q(x, y) = x · y` has `(q − 1) · photonCount (2(m + 1)) q` nonzero isotropic vectors
  (`isotropic_count`, by the recursion `W(m+1, c) = Σ_{a,b} W(m, c − ab)` and the fibre counts `2q − 1`, `q − 1` of
  `ab = c`), so `photonCount n p` isotropic lines over `F_p` (`photonCount_isotropic`). 135 at `n = 8, p = 2`; 32895 at
  `n = 16, p = 2`.
- **The photon at every dimension, no further hypothesis.** The constant vector has eigenvalue `photonCount (8k) p`
  (`photon_eigen`), and `R_n = ⊕_{j<n−1} εʲ ⊕ ε^{n/2−1}` is continuous with those Frobenius traces (`hasGaloisRep_photon`,
  `photon_woven`): the extra character sits at the ladder's centre `n/2 − 1`.
- **Gravity compression.** At every `σ ∈ Gal(ℚ̄/ℚ)`, `tr R_{8(k+1)}(σ) = χ⁴ tr R_{8k}(σ) + (1 + χ + χ² + χ³) +
  (χ^{8k+3} + ⋯ + χ^{8k+6})` (`photon_compress_character`, from `photonPoly_compress` in any commutative semiring): up
  eight dimensions is the boost by `ε⁴` with four new modes at each end; down is compression. A matter block
  `ρ ⊗ (εᵃ ⊕ ⋯ ⊕ ε^{a+3})` moves to `a + 4` under the boost (`matterBlock_boost`); `Δ` enters at 16 as `a = 0`
  (`mu16_eq_block`). That the true matter at `n + 8` is the boosted block is a hypothesis wherever it is used.
- **The mass gap.** `|λ| ≤ photonCount` for every eigenvalue (`abs_eigen_le`: nonnegative counts, row sums the photon
  count), so `gap ≥ 0` (`gap_nonneg`); on a connected neighbour graph (`Connected`, Kneser's strong approximation, a
  node) an eigenvector at the photon's eigenvalue is constant (`const_of_top`) and every photon-free eigenvalue is
  strictly below (`eigen_lt_of_connected`). Rank 8 has only the photon (`rank8_only_photon`). Rank 16 is
  `massGap_rank16_lattice` with `gap16 p = (1 + p + p² + p³)(1 + p¹¹ − τ(p))`, `gap16 2 = 31095 = 691 · 45`
  (`massGap_two`). A boosted block with the photon's edges has `gap_{n+8} = p⁴ gap_n` (`gap_compress`).
- **Matter at every dimension.** `globalHolonomy_of_unitary_member` applies `globalHolonomy_of_unitary` to every member.
  `globalHolonomy_of_5040`: the descent `QuadraticDescent (8k) ℓ`, a unitary transfer with grh-compact's theorem in the
  form it is proved (`UnitaryHolonomy5040`: over `ℚ(√-D, ζ₅₀₄₀)`, the CM fields of `WeilData` contain `ζ₅₀₄₀`), and the one
  node `Twist5040 ℓ G` (a representation of `Gal(ℚ̄/ℚ(√-D, ζ₅₀₄₀))` with the genus's traces gives one of
  `Gal(ℚ̄/ℚ(√-D))`), the same at every dimension, give `GlobalHolonomy`.
- **Top theorems.** `shtuka_every_dimension` (photon eigenvalue, isotropic count, `R_{8k}`, compression character, gap
  bounds, and `GlobalHolonomy` from the named nodes), `shtuka_one` (`rank8`, `globalHolonomy_rank8`, only the photon),
  `shtuka_two` (`rank16`, `GlobalHolonomy` from `DeligneDelta`), `massGap_every_dimension`.

## Where ERH works and where the touch needs Deligne

- **ERH (RH at `ℚ`) works on the zeros, never on the touch.** `photon_zero_lines`: under `RiemannHypothesis`, every zero of
  the photon factor `ζ(s − j)` in its strip has `Re s = j + ½`, a ladder of critical lines, the centre on `(n − 1)/2`, the
  outer horizon of rung `n`. In `ShtukaRungs`, `half_on_both_sides` uses `CriticalLine` only for the strip zeros of
  `ζ_K`. Nothing in the photon, the gap or `GlobalHolonomy` uses ERH.
- **The touch as boost against rotation.** `gap16_boost`: under Deligne's bound, `τ(p) = 2p^{11/2} cos θ_p` and
  `gap16 p = (1 + p + p² + p³) · 2√(p¹¹)(cosh η − cos θ_p) > 0`, `η = ½ log p¹¹` the photon's rapidity
  (`RH.BoostRotation.rank16_gap_angles`, in the tree).
- **The touch needs Deligne (Ramanujan for the matter block), not ERH.** `gap16_ge_touch` takes
  `|τ(p)| ≤ 2p^{11/2}` as hypothesis and gives `gap16 p ≥ (1 + p + p² + p³)(p^{11/2} − 1)² > 0`; the lattice alone gives
  only `gap16 p ≥ 0` (`tau_le_of_spectrum`, the weak bound `τ(p) ≤ 1 + p¹¹`). On `ssGenus` (`ShtukaRungs.shtuka_rungs`)
  the touch comes from `ramanujan_ssGenus`, whose Weil input is the FLT statement
  `ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt` (Weil's bound for the
  curve, weight 2). `DeligneDelta` (the existence of `ρ_Δ`, used by `shtuka_two`) is not the bound: the bound is purity.

## Open nodes

`Connected` (strong approximation, for strict positivity), `QuadraticDescent (8k) ℓ`, the unitary transfer over every
`ℚ(√-D)`, grh-compact's theorem over `ℚ(√-D, ζ₅₀₄₀)` (`UnitaryHolonomy5040`), `Twist5040`; at rank 16 `CLSpectrum` and
`DeligneDelta ℓ`; for the touch, Ramanujan for each matter block. For `k ≥ 3` the classes are not known: a member is data
with Kneser's count. The rank-24 matter parameters are not stated: no Chenevier–Lannes source is in `literature/`.

## In the tree (2026-12-13)

`ShtukaRungs.lean` and `ShtukaFamily.lean` moved raw (`git mv`, CLAUDE.md "The loop") to `Vendor/Whole/Dec13/ShtukaRungs/`,
modules `Vendor.Whole.Dec13.ShtukaRungs.<File>`, and `rank16_holonomy/Rank16MassGap.lean` (not in unit 64) to
`Vendor/Whole/Dec13/Rank16Holonomy/Rank16MassGap.lean`, once unit 64 (the glued genus and every intake file it imports) was
on main. Only import lines changed: each bare intake import became unit 64's modules, the definitions from
`Definitions.Def_U64_<Module>` (`GluedGenus`, `E8Holonomy`, `UnitaryTransfer`, `Rank16Defs`, `SSGenus`, `MyersPerry`,
`Ladder`, `LatticeClasses`, the FLT input props) and each theorem used from its `Theorems.Thm_<id>` (names unchanged), with
`import Mathlib` kept, since the intake modules had imported all of Mathlib through `GluedGenus`. The code chain and
`ERHDefs` were already tree imports. Each was built as its own lake target; `Axioms.lean` here prints all 69 theorems (the two
files and `Rank16MassGap`) from the tree, all `[propext, Classical.choice, Quot.sound]` (`Axioms.out`). `build.sh` and the
`.out` files are the earlier scratch build.
