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
