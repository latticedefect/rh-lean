# mixed_eichler_shimura — Eichler–Shimura in mixed characteristic, on the shtuka's curve (2026-12-14)

Tom: "cna you get all the Eichler–Shimura with everythign now", "we mihgt have to build them all ourselves and mixed
variaetyies", "the GRH proofs should be built lready", "doesn't levent have statements", "Yes, build it".

**The Lean.** In the tree at `Vendor/Whole/Dec14/MixedEichlerShimura/MixedEichlerShimura.lean`, module
`Vendor.Whole.Dec14.MixedEichlerShimura.MixedEichlerShimura`, namespace `RH.MixedEichlerShimura`: 6 theorems, 1 definition
(`SpecialFibreReduction.witness`), 1 structure and 1 node. Every declaration is on `[propext, Classical.choice, Quot.sound]`
(`Axioms.lean`, `axioms.out`). Built as its own lake target; imports only built modules (`Vendor/FLT`, the unit-64
statement of `ModularCurve_frobeniusQuadratic_JZero`, `Theorems.Thm_RH_GluedGenus_ramanujan_ssGenus`). Nothing was
downloaded or copied from outside: the FLT files it uses were already in `Vendor/FLT`.

## What was already in the tree

| piece | where | status |
|---|---|---|
| `T_ℓ = Fr + Ver` on `Pic⁰` of the modular curve of level `N` in characteristic `ℓ` | `ModularCurve.heckeFibreGeomLevelPic0_eq_add` (`Vendor/FLT/Definitions/Def_ModularCurve_CharLFrobeniusGeomLevel.lean`) | proved |
| `Ver ∘ Fr = ℓ` there | `frobeniusPullbackGeomLevelPic0_frobeniusPushforwardGeomLevelPic0` | proved |
| `Fr² − T_ℓ Fr + ℓ = 0` there (Eichler–Shimura on the special fibre) | `eichlerShimura_special_fibre_pic0_level_of_isCurveOver` | proved |
| the same relation for a commuting Hecke family whose `T_ℓ` is `Fr + Ver` | `specializationWitnessData_relation_of_commutingFamily` (`Def_ModularCurve_CharLSpecialFibrePic0CommutingFamilyBridge.lean`) | proved |
| FLT's packaging of the reduction: `IsSpecialization`, `SpecialFibreRelation`, `SpecializationExists` (`Def_HeckeGalois_EichlerShimura.lean`), `SpecializationWitnessData` (`Def_ModularCurve_SpecializationWitness.lean`) | `Vendor/FLT` | definitions only; FLT's proofs from them are not in the tree |
| Eichler–Shimura on `J₀(N)` over `ℚ̄`, `σ² − T_ℓ σ + ℓ = 0` on `p`-power torsion | `RHIntake.FLTInputs.ModularCurve_frobeniusQuadratic_JZero` | an FLT statement, a hypothesis (`hES`) of `RH.GluedGenus.ramanujan_ssGenus` |

## What this adds

| Lean | statement |
|---|---|
| `sp_smul_of_heckeGen` | a map that takes each Hecke generator to `fam.T q` is linear over the whole Hecke algebra (`fam.module`) |
| `isSpecialization_of_witness` | a `SpecializationWitnessData` gives `IsSpecialization` and `SpecialFibreRelation` |
| `specializationExists_of_witness` | witnesses at every `A` over every `ℓ ∤ Np` give `SpecializationExists` |
| `frobeniusQuadratic_of_specializationExists` | **the mixed-characteristic step**: `SpecializationExists ⇒ FrobeniusQuadratic`. Reduce `σ²x − T_ℓ σx + ℓx`; it lands on `F²y − T_ℓ Fy + ℓy = 0`; injectivity on `p`-power torsion gives `0` |
| `SpecialFibreReduction N p ℓ A` (structure) | the reduction of `J₀(N)` at `A` over `ℓ` to `Pic⁰` of the curve over an algebraically closed `κ` of characteristic `ℓ`: a commuting Hecke family whose `T_ℓ` is `Fr + Ver`, and `sp` commuting with Hecke generators, inertia-invariant, Frobenius to `Fr`, injective on `p`-power torsion |
| `SpecialFibreReduction.witness` | such a reduction is a `SpecializationWitnessData`, its relation supplied by the proved special-fibre Eichler–Shimura |
| `JZeroReduction` (node) | `J₀(N)` has a `SpecialFibreReduction` at every place over every `ℓ ∤ Np`, for every `N`, `p` |
| `frobeniusQuadratic_JZero_of_reduction` | **door**: `JZeroReduction ⇒ ModularCurve_frobeniusQuadratic_JZero` |
| `ramanujan_ssGenus_of_reduction` | **door on the shtuka**: `RH.GluedGenus.ramanujan_ssGenus` with `hES` replaced by `JZeroReduction` |

So Eichler–Shimura on `J₀(N)` is no longer an outside statement on the shtuka's route: the relation itself is proved, and the
one open input is the reduction map from characteristic `0` to characteristic `ℓ`.

## The congruence relation on points (`KroneckerRoots.lean`, Tom: "Yes, prove it")

In the tree at `Vendor/Whole/Dec14/MixedEichlerShimura/KroneckerRoots.lean`, module
`Vendor.Whole.Dec14.MixedEichlerShimura.KroneckerRoots`, namespace `RH.MixedEichlerShimura`: 8 theorems and 1 definition,
all on `[propext, Classical.choice, Quot.sound]` (`axioms.out`). It imports only FLT's `KroneckerTransport` (with Mathlib).
`SEARCH.md` explains why this is the piece to prove: both GRH proofs take weight 2 as an input.

| Lean | statement |
|---|---|
| `valuationSubring_integers`, `mem_of_isIntegral` | a valuation subring `A ⊆ K` is the ring of integers of its valuation; an element of `K` integral over `A` lies in `A` |
| `kroneckerFibre A data a` (def) | `Φ_ℓ(a, Y)` over `A`: the `T_ℓ`-fibre of the point `j = a` |
| `kroneckerFibre_monic` | it is monic |
| `kroneckerFibre_eq_prod` | over an algebraically closed `K` it splits into linear factors over `A` |
| `card_roots_kroneckerFibre`, `roots_kroneckerFibre_map` | all of its roots in `K` lie in `A`, with multiplicity: the Hecke neighbours of an integral point are integral |
| `map_residue_kroneckerFibre` | from `KroneckerCongruence`: reduced to the residue field (characteristic `ℓ`) it is `(ā^ℓ − Y)(ā − Y^ℓ)` |
| **`roots_kroneckerFibre_residue`** | **the congruence relation on points**: the `ℓ + 1` roots reduce to `ā^ℓ` once and to the `ℓ`-th root `c` of `ā` `ℓ` times, `{ā^ℓ} + ℓ • {c}`. In divisor terms the reduction of `T_ℓ(a)` is `Fr_*(ā) + Fr^*(ā)` |

What it proves: Eichler–Shimura's `T_ℓ ≡ Fr + Ver` on the points of the `j`-line, from Kronecker's congruence, in our tree.
What it does not yet give:
- **Inputs.** `KroneckerCongruence ℓ data` for the actual modular polynomial is an FLT statement here
  (`ModularCurve_kroneckerCongruence`, a hypothesis of `ramanujan_ssGenus`).
- **Level `N`.** Places of `X₀(N)` carry `j` and `j_N`, not `j` alone.
- **`Pic⁰`.** The passage from points to `Pic⁰` of FLT's function-field model of `X₀(N)`, i.e. FLT's `heckeOperatorAlong` (the
  correspondence through `X₀(Nℓ)`) on places.

With those, `JZeroReduction`'s Hecke clause follows.

## From places to `Pic⁰` (`PicCongruence.lean`, Tom: "do level N and get it to Pic0")

In the tree at `Vendor/Whole/Dec14/MixedEichlerShimura/PicCongruence.lean`: 2 theorems and the node, on the standard axioms.
- **`PlaceCongruence`** (node): for every place reduction `r` from `X₀(N)` over `ℚ̄` to `modularFunctionFieldC` over the
  residue field, and every place `P`, `r_*(T_ℓ P) = Fr_*(r P) + Fr^*(r P)`. Here `T_ℓ` is FLT's `heckeDivBar`, the
  correspondence through `X₀(Nℓ)`, and `Fr + Ver` is `heckeFibreGeomLevel`.
- **`mapDomain_heckeDivBar_of_places`**: the place-by-place equation gives `r_* ∘ T_ℓ = (Fr_* + Fr^*) ∘ r_*` on every
  divisor.
- **`heckeCongruence_pic0`**: given FLT's inputs for `T_ℓ` (integral degeneracy maps, principal divisors on `X₀(Nℓ)`, the
  fundamental identity, finiteness, the norm formula), a reduction of `X₀(N)` to the curve mod `ℓ`
  (`LaurentReductionInputs`) and `PlaceCongruence`: for every `x ∈ J₀(N)`, `red (T_ℓ x) = (Fr + Ver)(red x)`.

So `Pic⁰` is done once the congruence holds on places, at any level `N`. What `PlaceCongruence` still needs, at level `N`:
1. **`T_ℓ` on a place.** `T_ℓ(P)` as the sum over the places `w` of `X₀(Nℓ)` above `P` along `q ↦ q^ℓ`, weighted by
   ramification, of their restrictions along the inclusion. This is FLT's statement `Divisor_correspondence_single`
   (`hCorr`), already a hypothesis of `ramanujan_ssGenus`.
2. **Those restrictions as roots.** They are the places whose coordinates `(j, j_N)` are the roots of `Φ_ℓ` over those of
   `P`, with multiplicity. This needs the degree `ℓ + 1` of `X₀(Nℓ) → X₀(N)` and a norm computation (`Φ_ℓ(j, Y)` is the
   characteristic polynomial of `j(q^ℓ)`). Not in the tree.
3. **Reduction commutes with coordinates.** `j(r Q) = residue(j(Q))` for `j(Q)` integral, from the `ord` clause of
   `IsLaurentPlaceReduction`. Not written.
4. **Kronecker.** The `j`-coordinates reduce to `ā^ℓ` once and `ā^{1/ℓ}` `ℓ` times: `roots_kroneckerFibre_residue`
   (proved). At level `N` the same applies to `j_N`, consistently: the neighbour reducing to `ā^ℓ` has `j_N` reducing to
   `ā_N^ℓ`.
5. **Frobenius on places.** `Fr_*` sends the place with coordinates `(ā, ā_N)` to `(ā^ℓ, ā_N^ℓ)`, and `Fr^*` is `ℓ` times
   its preimage: FLT (`frobeniusGeomLevel_jq`, `frobeniusGeomLevel_jqN`, `verOnPlacesGeomLevel_frobOnPlacesGeomLevel`,
   proved). Points with the same coordinates but different places (singular points of the plane model `Φ_N(j, j_N) = 0`)
   need a separate argument.

## The congruence on the `j`-line, in FLT's places (`LevelOneCongruence.lean`, Tom: "Yes, start it")

In the tree at `Vendor/Whole/Dec14/MixedEichlerShimura/LevelOneCongruence.lean`: 13 theorems and 3 definitions, all on
the standard axioms. FLT's moduli layer (`Def_ModularCurve_SpecializeModuli`) already had the `j`-line mod `ℓ`, with the
following, which is piece 2 at level 1:
- places `charLGeomPlaceOfPoint κ a` indexed by `j`-values;
- `specializeModuli r`, which reduces a formal sum of `j`-values to a divisor of places.

It did not have Frobenius moving those places; neither port has it either (grh-compact's Frobenius is absolute Frobenius
on schemes). Added:
- **`place_eq_of_le`**: a place whose valuation ring contains another place's is that place (a DVR's valuation overrings
  are itself and the field; Mathlib's `ofPrime_idealOfLE`, `ofPrime_bot`, `ofPrime_top`).
- **`eq_placeOfPoint`**: a place of `K(X)` where `X` is integral and `X − b` is not a unit is the place `X = b`, via
  `polynomial_mem` and `valuation_polynomial_eq_one`, with `num`/`denom` and coprimality.
- **`eq_charLGeomPlaceOfPoint`**: the same on FLT's `j`-line, through `ratFuncEquivCharLOneC` (`X ↦ j`).
- **`frobOnPlaces_charLGeomPlaceOfPoint`**: `Fr(P_a) = P_{a^ℓ}`.
- **`verOnPlaces_charLGeomPlaceOfPoint`**: `Ver(P_a) = P_c` for `c^ℓ = a`.
- **`heckeFibreGeomLevel_charLGeomPlaceOfPoint`**: `(Fr_* + Fr^*)(P_a) = P_{a^ℓ} + ℓ·P_c`.
- **`specializeModuli_heckeModuli`**: specializing `T_ℓ(a)` (`heckeModuli`, the `ℓ + 1` neighbour `j`-values) with
  `residueOrZero` gives `(Fr_* + Fr^*)(P_ā)`. This is the congruence relation on the `j`-line in FLT's places, from
  `roots_kroneckerFibre_residue`.

Still between this and `PlaceCongruence`:
- **Piece 1.** FLT's characteristic-`0` `T_ℓ` on `J₀(N)` is the correspondence `heckeDivBar` on places of the q-expansion
  model `laurentBaseChange ℚ̄ (modularFunctionFieldFull N)`, not a moduli dictionary. Matching the two (a place of that model
  ↔ its `j`-value, `T_ℓ` of a place ↔ `heckeModuli`), and FLT's place reduction `r` ↔ `specializeModuli residueOrZero`, is
  not done.
- **Level `N`.** Places carry `j_N`; the Kronecker pairing of `j` and `j_N` needs the moduli interpretation (FLT's
  `Gamma0Pair`, `ModuliPoint`).

## Piece 1, first part: FLT's characteristic-`0` model is its model over `ℚ̄` (`CharZeroModel.lean`, Tom: "Yes, piece 1")

In the tree at `Vendor/Whole/Dec14/MixedEichlerShimura/CharZeroModel.lean`: 5 theorems and 3 definitions, standard
axioms.
- **`laurentBaseChange_modularFunctionFieldFull`**: for every field `L ⊇ ℚ` and every `N`, the base change of
  `modularFunctionFieldFull N` (the field of `J₀(N)`) to `L` is `modularFunctionFieldFullC L N`, the field the FLT tree
  builds over any `L`. Proved by `coeffEmb_image_divisorExpansions` (`j(q^d) ↦ j(q^d)`, from FLT's `coeffMap_qExpand`,
  `coeffMap_jqModC`) and induction on the adjoined field.
- **`laurentBaseChange_modularFunctionFieldFull_one`**: at level 1 it is the `j`-line `modularFunctionFieldC L 1`.
- **`jLineEquiv`, `placeOfJ`, `jBar`, `eq_placeOfJ`**: the places of `J₀(1)`'s model are the places `j = a`; such a place
  is determined by the value of `j` (through `eq_charLGeomPlaceOfPoint`, which holds over any field).

What FLT already had for the rest of piece 1 (proved, in `Vendor/FLT/Theorems`):
- `finrank_adjoin_jqModC_modularFunctionFieldFullC_eq_dedekindPsi`: over any field `K` with `N ≠ 0` in `K`, the degree of
  `X₀(N)`'s field over `K(j)` is `ψ(N)`.
- `transcendental_jqModC`.
- `ModularPolynomialData.fibrePoly_j_eq_prod_veluQuotient_j_of_transcendental`: the roots of `Φ_ℓ(j(E), Y)` are the
  `j`-invariants of the `ℓ + 1` Vélu quotients (the moduli reading, for level `N`).
- `CharLSpecialFibreLevelNDictionary`.

Left in piece 1 at level 1:
- **(b) `T_ℓ` of a place as the roots of `Φ_ℓ`.** `heckeDivBar (P_a) = Σ_b P_b` over the roots of `Φ_ℓ(·, a)`. The route is
  FLT's norm formula: `T_ℓ(div(j − a)) = div(N(j(q^ℓ) − a))`, with `N(j(q^ℓ) − a) = ±Φ_ℓ(j, a)` from the degree `ℓ + 1` and
  `Φ_ℓ(j, j(q^ℓ)) = 0`. Also needed: the divisor of a polynomial in `j`, and `T_ℓ(P_∞) = (ℓ + 1) P_∞`.
- **(c) FLT's place reduction on `placeOfJ`.** `r(placeOfJ a) = P_ā`. The route is the divisor clause of
  `IsLaurentPlaceReduction` applied to `j − a`, given the divisors `P_a − P_∞` and `P_ā − P_∞` of `j − a` on the two
  sides.

## Piece (c): FLT's place reduction on the `j`-line (`PlaceReduction.lean`, Tom: "Yes, do (c)")

In the tree at `Vendor/Whole/Dec14/MixedEichlerShimura/PlaceReduction.lean`: 3 theorems, standard axioms.
- **`reduction_placeOfJ`**: let `r` be any place reduction (`IsLaurentPlaceReduction`) from the characteristic-`0` model
  of `X₀(1)` to the `j`-line over the residue field of `A`, and let `a ∈ A`. Then `r (j = a) = (j = ā)`.
- **Proof.** The divisor clause applied to the integral function `j − a` says
  `r_*(div(j − a)) = div(j̄ − ā)`. The right side is positive at `j = ā`, because `j̄ − ā` is integral and not a unit
  there. So some place `P` that `r` sends to `j = ā` has `ord_P(j − a) > 0`, and `eq_placeOfJ` makes `P` the place
  `j = a`. No full divisor computation is needed. `ord_pos_of_mem_of_inv_not_mem` and `mem_and_inv_not_mem_of_ord_pos`
  translate between order and membership.
- **Input.** `HasPrincipalDivisors` on the characteristic-`0` model, as in FLT's own statements.

So at level 1 FLT's reduction of places is the specialization of `j`-values. FLT's `T_ℓ` of `j = a` is piece (b), below.

## Piece (b): FLT's `T_ℓ` of `j = a` as the roots of `Φ_ℓ` (`HeckeRoots.lean`, Tom: "Yes, do (b)")

In the tree at `Vendor/Whole/Dec14/MixedEichlerShimura/HeckeRoots.lean`: 44 theorems, standard axioms.
- **`heckeDivBar_placeOfJ`**: let `L` be algebraically closed of characteristic `0`, `ℓ` prime, and `data` any
  `ModularPolynomialData ℓ`. Given FLT's `T_ℓ` inputs (`hα`, `hβ`, `HasPrincipalDivisors` on both models, `FiniteAlong`,
  `NormFormulaAlong`), `T_ℓ(j = a) = Σ (j = b)`. The sum runs over the roots `b` of `Φ_ℓ(a, Y)`, with multiplicity.
- **Proof.**
  1. FLT's `T_ℓ` is `α_* β^*`. By FLT's norm formula, `T_ℓ(div f) = div(Norm(β f))` (`heckeDivBar_div`).
  2. `Norm(β(j − a)) = (−1)^(ℓ+1) Φ_ℓ(j, a)` (`norm_beta_jBar_sub`). The level-`ℓ` field is `F(j(q^ℓ))`
     (`adjoin_betaJ_eq_top`), and `Φ_ℓ(j, Y)` is the minimal polynomial of `j(q^ℓ)`. That uses FLT's
     `irreducible_map_ratFunc_of_natCast_ne_zero`, moved along `L(X) ≅ L(j)`, and `ModularPolynomialData.eval_eq_zero`.
     The norm is then read off the power basis (`norm_sub_algebraMap_of_adjoin_eq_top`).
  3. The places of the `j`-line are `j = b` and the poles of `j` (`placeOfJ_or_pole`). At `j = b`, a polynomial in `j` has
     order equal to its root multiplicity at `b` (`ord_placeOfJ_aeval`, with `X − b` a uniformizer).
  4. `T_ℓ` keeps poles over poles (`heckeDivBar_pole_support`) and places `j = b` over places `j = b'`
     (`heckeDivBar_finite_support`). If `j` is integral at a place of the level-`ℓ` curve, so is `j(q^ℓ)`, since
     `Φ_ℓ` is monic and valuation rings are integrally closed; by symmetry, the converse holds too.
  5. Write `(j = a) = div(j − a) + P` with `P` on the poles. At `j = b`, `T_ℓ(j = a)` has multiplicity
     `ord_b Φ_ℓ(j, a) = mult_b Φ_ℓ(X, a) = mult_b Φ_ℓ(a, Y)`.
- **Symmetry is no longer a hypothesis.** FLT's `evalSymm_of_prime` proves `EvalSymm` for every `ModularPolynomialData`
  at a prime. `swapBivar_eq_of_evalSymm` turns it into `Φ_ℓ(X, a) = Φ_ℓ(a, X)` (`phiAt_eq_phiFibre`).
- **Door that applies it:** `placeCongruence_one` (below), through `heckeDivBar_placeOfJ_of_div`, the same statement
  with the divisor of `j − a` as an argument instead of `HasPrincipalDivisors` on the `j`-line.

## The join: `PlaceCongruence 1` (`PlaceCongruenceOne.lean`, Tom: "okay join and wire it all in please")

In the tree at `Vendor/Whole/Dec14/MixedEichlerShimura/PlaceCongruenceOne.lean`: 41 theorems and 5 definitions,
standard axioms.
- **`placeCongruence_one`**: `PlaceCongruence 1 ℓ A data hKr hα hβ`, i.e. `r_*(T_ℓ P) = Fr_*(r P) + Fr^*(r P)` for
  every place reduction `r` and every place `P` of `X₀(1)`. It is proved for every prime `ℓ`, every place `A` of `ℚ̄`
  over `ℓ` with algebraically closed residue field, and every `ModularPolynomialData ℓ` with Kronecker's congruence.
  It assumes FLT's `T_ℓ` inputs (`hα`, `hβ`, `HasPrincipalDivisors` at level `ℓ`, `FiniteAlong`, `NormFormulaAlong`).
  No other hypothesis.
- **The three kinds of place.**
  1. `j = a` with `a ∈ A` (`placeCongruence_placeOfJ_of_mem`). `T_ℓ(j = a)` is the sum over the roots of `Φ_ℓ(a, Y)`.
     The roots are integral (`phiFibre_coe`, `roots_kroneckerFibre_map`), and `r(j = b) = (j = b̄)`
     (`reduction_placeOfJ_coe`). The roots reduce to `ā^ℓ` once and `ā^{1/ℓ}` `ℓ` times
     (`roots_kroneckerFibre_residue`), which is `heckeFibreGeomLevel_charLGeomPlaceOfPoint`.
  2. `j = a` with `a ∉ A` (`placeCongruence_placeOfJ_of_not_mem`). No root of `Φ_ℓ(a, Y)` is integral. If `b` were,
     `a` would be a root of the monic `Φ_ℓ(b, Y)` over `A`, by `eval_phiFibre_eq_eval_phiAt` and `phiAt_eq_phiFibre`.
     `r` sends each `j = b` to the cusp (`reduction_placeOfJ_of_not_mem`), so both sides are `(ℓ + 1)` times the cusp.
  3. The cusp (`placeCongruence_cuspJ`). `T_ℓ(∞) = (ℓ + 1)∞` (`heckeDivBar_cuspJ`, from `ord_∞ Φ_ℓ(j, 0) = −(ℓ + 1)`),
     `r(∞) = ∞̄` (`reduction_cuspJ`), and `Fr` and `Ver` fix `∞̄` (`frobOnPlaces_cuspC`, `verOnPlaces_cuspC`).
- **The cusp** is defined on `K(X)` as the image of the place `X = 0` under `X ↦ 1/X` (`invX`, `placeInfty`). Facts:
  - it is the only place where `X` is not integral (`eq_placeInfty`);
  - `ord_∞ X = −1`, and a polynomial `g` has `ord_∞ g = −deg g` (`ord_placeInfty_algebraMap`, through the reverse
    polynomial);
  - on the two `j`-lines it is `cuspJ` (characteristic `0`) and `cuspC` (characteristic `ℓ`).
- **No principal-divisor hypothesis on the `j`-line.** The divisor of `j − a` is `(j = a) − ∞` (`ord_jBar_sub`). So
  `heckeDivBar_placeOfJ_of_div` and `reduction_placeOfJ_of_div` (`PlaceReduction.lean`, through
  `mapDomain_div_jBar_sub`) take it directly. The reductions use only the divisor clause of `IsLaurentPlaceReduction`:
  on `j` for the cusp, and on `a⁻¹ j − 1` for `a ∉ A`. The latter is integral and reduces to `−1`, so
  `r_*((j = a) − ∞) = 0`.
- **Wire.** `SpecialFibreData.ofLevelOne` builds `SpecialFibreData 1 p ℓ A` from its other fields; its `places` field is
  `placeCongruence_one`. So at level `1`, the open input of `ramanujan_ssGenus_of_specialFibreData` no longer contains
  `PlaceCongruence`; what is left at level `1` is the reduction (`hIn`), Frobenius to `Fr` and injectivity on torsion.
  The route quantifies over every level `N`. At level `N > 1`, `PlaceCongruence N` is still open. Its level-`N` form
  needs `j_N` (the pairing `(j, j_N)` with FLT's moduli and Vélu-quotient theorems); level `1` is the template.

## Join 1: the congruence on places to the shtuka (`JZeroJoin.lean`, Tom: "Yes, join 1 first")

In the tree at `Vendor/Whole/Dec14/MixedEichlerShimura/JZeroJoin.lean`: 3 theorems and 1 structure, standard axioms. The route
now runs end to end in Lean:

```
PlaceCongruence (node, inside SpecialFibreData)
  → heckeCongruence_pic0                           red (T_ℓ x) = (Fr + Ver)(red x) on J₀(N)
  → frobeniusQuadratic_JZero_of_specialFibreData   FLT's hES: σ² − T_ℓσ + ℓ = 0 on J₀(N)
  → ramanujan_ssGenus_of_specialFibreData          the shtuka's Ramanujan bound (RH.GluedGenus.ramanujan_ssGenus)
```

**`SpecialFibreData N p ℓ A`** is the per-prime bundle. Its fields:
- the residue field is algebraically closed, and `modularFunctionFieldC` over it is a curve;
- Kronecker's data;
- FLT's inputs for `T_ℓ` on `J₀(N)`;
- a reduction `LaurentReductionInputs` to `modularFunctionFieldC`;
- **`PlaceCongruence`**;
- Frobenius to `Fr`;
- injectivity on `p`-power torsion.

Its `T_ℓ` clause on `Pic⁰` and `Ver ∘ Fr = ℓ` are theorems, not fields. Only `T_ℓ` is used, not the whole Hecke algebra,
and there is no inertia clause. The earlier door `ramanujan_ssGenus_of_reduction` (through `JZeroReduction`, FLT's packaging
with a full Hecke family) stays; this one is the sharper.

How the level-1 files relate: `KroneckerRoots → LevelOneCongruence → CharZeroModel → PlaceReduction` prove
`PlaceCongruence`'s content on the `j`-line (points, FLT's places, the characteristic-`0` model, the reduction of places),
and `HeckeRoots` proves piece (b); `PlaceCongruenceOne` joins them into `PlaceCongruence 1`. They are the level-1 template; the shtuka's route uses `SpecialFibreData` at the level `p` of
`ramanujan_ssGenus`.

## Level `N` (Tom: "Yes, start level N"): what the route needs and what is missing

**Which level the route needs.** `ramanujan_ssGenus` → `ramanujan_every_level_vendored` (`Vendor/Nov19/FLTRamanujanLevels.lean`)
applies `hES` once, as `hES p r …`: FrobeniusQuadratic on `J₀(p)`, where `p` is the prime of the supersingular genus and
`r` is an auxiliary torsion prime. So the shtuka needs `PlaceCongruence p` for primes `p ≠ ℓ`, not every `N`. The door
`frobeniusQuadratic_JZero_of_specialFibreData` asks for `SpecialFibreData` at every `N` only because `hES` is stated
for every `N`.

**Why level `1` does not carry over.** At level `1` the places are the `j`-values and the cusp: the `j`-line is
`L(X)`. At level `p`, a place of `X₀(p)` is an elliptic curve with a cyclic subgroup of order `p`. At singular points
of the plane model `Φ_p(j, j_p) = 0`, the pair `(j, j_p)` does not determine the place. This happens at `j = 0, 1728`,
and at CM points where two `p`-isogenies have isomorphic targets. So the level-`1` method (divisors of `j − a`,
norms, root multiplicities) does not pin `T_ℓ` down place by place. FLT's moduli dictionary is the tool.

**What FLT has (`Vendor/FLT`, proved):**
- the place of a moduli point (`ModuliPoint N K`, `IsModuliPlaceOf`, `ModuliTestDatum`): it exists
  (`isModuliPlaceOf_nonempty`) and is unique (`eq_of_isModuliPlaceOf`), for `K` algebraically closed with `N ≠ 0` in `K`;
- its restriction along the forgetful map to level `M ∣ N` (`isModuliPlaceOf_restrictAlong_inclusion`);
- Frobenius on moduli places is the Frobenius twist of the point (`isModuliPlaceOf_map_frobenius_smul`);
- Vélu at the function-field level: `j(q^d) ↦ j(E/C_d)` (`exists_equiv_algHom_…_cyclicQuotientJ`,
  `bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j`);
- Vélu's formulas over rings and their compatibility with ring maps (`map_veluXR`, `map_veluQuotient2`);
- the Tate curve against `j(q^N)` (`cyclicQuotientJ_tateLaurent_baseChange_eq_jqNModC_of_le_zmultiples`).

**Missing, as four pieces of `PlaceCongruence p`:**
- **(N1) Places of `X₀(p)`.** Every place where `j` is integral is a moduli place (FLT proves existence per point,
  not this surjectivity); the other places are the two cusps `∞` (FLT's `qInftyPlaceMod`) and `0`.
- **(N2) `T_ℓ` on moduli places, characteristic `0`.** `T_ℓ(E, C) = Σ_D (E/D, (C + D)/D)` over the `ℓ + 1` subgroups
  `D` of order `ℓ`. It needs the restriction along `β` (`q ↦ q^ℓ`) of the moduli place of `(E, C, D)` at level `pℓ` to
  be the moduli place of `(E/D, (C + D)/D)`: a test datum for the quotient (Vélu over the valuation ring), and
  `j(E/C_{dℓ}) = j((E/D)/C'_d)`.
- **(N3) Reduction of moduli places.** `r(place of x) = place of x̄` for `x` with good reduction at `A`, from the divisor
  clause of `IsLaurentPlaceReduction`.
- **(N4) Eichler–Shimura on moduli points.** For `E` with good reduction at `A` and `ℓ ≠ p`, the `ℓ + 1` quotients
  `(E/D, (C + D)/D)` reduce to the Frobenius twist `x̄^{(ℓ)}` once and to the point `y` with `y^{(ℓ)} = x̄` `ℓ` times.
  This is the moduli form of `roots_kroneckerFibre_residue`. It needs the reduction of the isogeny `E → E/D`: the
  subgroup `D` in the kernel of reduction gives Frobenius, the others give Verschiebung.
- **(N5) Boundary.** Points with `j ∉ A` (multiplicative reduction) and the two cusps reduce to cusps of `X₀(p)` mod `ℓ`.
  Which cusp depends on whether `C` lies in the torus (FLT's Tate-curve theorem).

The real content is (N4) with the dictionary (N2), (N3) that carries it to FLT's places. (N1) and (N5) are the
moduli and boundary bookkeeping. Each of (N2)–(N4) is new Lean on elliptic curves over valuation rings; none is in
FLT, Mathlib or the ports.

## Open: `JZeroReduction`, and where it can be filled from

- **FLT's q-expansion reduction** (statements in the tree, hypotheses of `ramanujan_ssGenus`):
  `ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt` (Frobenius to the curve's Frobenius) and
  `ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero` (injective on prime-to-`ℓ` torsion) give two of
  the four clauses, for `J_H` and the q-expansion model of the special fibre (`qExpFrobeniusPushforwardModL`), not for
  `modularFunctionFieldC κ N`. Joining them needs: `J_H` at `H = ⊤` equals `J₀(N)` (`hField` is the field equality), the
  q-expansion special fibre equals `modularFunctionFieldC κ N` with the same Frobenius, and Hecke commuting with reduction.
  With those, `JZeroReduction` would follow from statements `ramanujan_ssGenus` already takes, and `hES` would leave it.
- **grh-compact's integral models** (`Ports/GrhCompact/Lib/Shimura/`, built): `KernelReduction` (Cartier; finite flat
  kernels detected on `ℂ`-points), `IntegralModel/ModelExistence` (`exists_model`: integral Kuga–Sato models for
  `GU(1, n−1)` with Hecke covers), `CongruenceRelation/CongruenceStep` (Wedhorn's congruence relation at a split place,
  pointwise). These are abelian schemes over valuation rings `V ⊆ ℂ`, not `Pic⁰` of function fields; no map between the two
  is in the tree.
- `inertia_comm` is one of the four clauses because FLT's `SpecializationWitnessData` has it; the door to
  `FrobeniusQuadratic` does not use it.

## Eichler–Shimura already proved in the tree on the unitary side (not wired here)

grh-compact proves the congruence relation for `GU(1, n−1)` at every `n` in mixed characteristic: the field
`Model.congruence` (`Lib/Shimura/Uniformisation/RiemannFormAdelic.lean`) of the models that `exists_model` produces, and
`Lib/GaloisRep/Main/SeedRepresentation.lean` (`exists_rep_of_cuspidal_type`) turns it into Galois representations whose
Frobenius characteristic polynomials are the Hecke polynomials, for forms on definite unitary groups (`StablyUnram E`). That
is Eichler–Shimura at every dimension. Joining it to the shtuka family (`RH.ShtukaFamily`, `UnitaryHolonomy5040`) is the matter
seam that `plans_2026-12-14/proof_stitch/NOTES.md` §6 read as not a definitions match (base change from `ℚ(√-D)`, exact
traces). Not wired here.

## Record read for this pass

`dag/STATE.md` (Weil–Eichler row, kind 5, the glued genus, shtuka_rungs, ogg_shtuka, proof_stitch rows), `dag/ROUTES.md`
head (generated 2026-12-12, before the GRH port), `dag/graph.jsonl` and `dag/intake_graph.jsonl` (searched for
`heckeFibreGeomLevelPic0_eq_add`, `ESWeilDatum`, `ramanujan_of_eichler`, `weil_conjectures_curves`, `frobeniusQuadratic`,
`EichlerShimura`, `eichlerCorrespondence`), `plans_2026-11-16/brandt_ramanujan/NOTES.md`,
`plans_2026-11-19/flt_ramanujan/NOTES.md` (head), `plans_2026-12-12/openai_erh/NOTES.md` (shtuka section),
`plans_2026-12-14/grh_full_port/NOTES.md`, the FLT files named above, grh-compact's `Lib/Shimura` file list with
`CongruenceStep`, `KernelReduction`, `ModelExistence` and the `Model` structure, Alpöge's 41 statements (none is
Eichler–Shimura). Not read: `RH.EsTower` beyond `ESWeilDatum`, `plans_2026-11-12/weil_eichler_stacks/`, grh-compact's
`Lib/PadicComparison`.
