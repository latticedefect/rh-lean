> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# The Weil–Eichler chain: AxiomMath's Weil conjectures, FLT's Eichler–Shimura, the Brandt tower (2026-11-07)

Tom: "we are evaluating if the axiom math can fill gaps and unlock", "test it in lean here in intake", "what we need to
fiure out is Eichelr shiumar … no more finate shit … brandt tower", "Write it up". Read the Lean, not this page, when they
disagree. Every file below is in `intake/raw/plans_2026-11-07/weil_deligne/` (rh-lean's own tests) or a byte copy in
`intake/raw/axiommath_weil/`, `intake/raw/axiommath_stacks/` (MANIFEST rows of 2026-11-07); nothing here is in the DAG.

Status words: **SEALED** (frozen, tag `sealed/<id>`), **COMPILED** (compiled at the pin v4.33.1 / Mathlib 0df444a,
`#print axioms` `[propext, Classical.choice, Quot.sound]`, in an intake file), **CITED** (taken as a hypothesis in a
COMPILED test, with its source named), **OPEN** (no proof and no source).

## The chain

```
every Brandt level's Hodge hypothesis, at every Hecke prime, without certificates
 └ RH.EsTower.pencil_hodge_of_eichler : EichlerCorrespondence → HodgeHyp (pencilForm …) ........... SEALED
    └ RH.EsTower.EichlerCorrespondence m B primes .................................. COMPILED from BrandtHalf
       │   (EichlerFromFLTWeil.lean, eichlerCorrespondence_of_brandtHalf)
       ├ ESWeilDatum ℓ built from FLT's Pic⁰ maps ....................................... COMPILED
       │   (ESWeilFromFLT.lean: Ver∘Fr = ℓ and T = Fr + Ver from Vendor/FLT; Fr∘Ver = ℓ derived from Fr surjective)
       │  ├ its `weil` field: ‖α‖ = √ℓ for the eigenvalues of Fr ...................... COMPILED from cited inputs
       │  │   (ESWeilFromWeilKummer.lean: AxiomMath weil_conjectures + Lefschetz count on V + Weil pairing,
       │  │    through Deligne's Lemme 1.5.2, Stacks PositiveExponentialSums, compiled verbatim)
       │  └ RH.EsTower.ESWeilDatum.hecke_eigenvalue_bound: Ramanujan for Fr + Ver ......... SEALED
       └ BrandtHalf: Brandt cusp eigenvalues are eigenvalues of ρ T_ℓ .................. COMPILED from φ
           (BrandtHalfFromEmbedding.lean, brandtHalf_of_embedding)
           └ φ: a Hecke-equivariant embedding of the Brandt cusp module into V ............ OPEN (cited)
```

## Each link

| link | status | Lean | source |
|---|---|---|---|
| Deligne's Lemme 1.5.2 (power-sum positivity ⇒ eigenvalue bound), plain and Rankin form | COMPILED (verbatim) | `Stacks.EtaleCohomology.norm_le_of_eventually_re_sum_pow_sub_sum_pow_nonneg`, `norm_le_of_forall_rankin` | AxiomMath/Stacks @ 012108f, Mathlib-only imports |
| the Weil conjectures, Mathlib-only statement | CITED (statement elaborates at the pin; proof needs Stacks, not compiled here) | `WeilConjecturesStatement` (`hW`) | AxiomMath/Weil @ 27cdb20 `LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures` |
| Lefschetz count on the Tate module V (`#X(E) = 1 + ℓ^m − ∑ λ^m`), with an extension of each degree | CITED | `hLef` | AxiomMath/Weil's Kummer sequence `Stacks.Kummer.exact_globalUnits_sheafH_rootsOfUnity_picard_of_smoothCurve` and trace formula; behind them more than 400 Stacks files (closure count capped at 400) |
| Weil pairing: eigenvalues of Fr stable under `λ ↦ ℓ/λ` | CITED | `hdual` | — |
| `weil` field of `ESWeilDatum` from the three above | COMPILED | `test_ramanujan_of_weil_kummer` | — |
| Ver ∘ Fr = ℓ, T = Fr + Ver on `Pic⁰` in characteristic ℓ | COMPILED (FLT, vendored) | `frobeniusPullbackPushforwardGeomLevelPic0OfIsCurveOver`, `heckeFibreGeomLevelPic0OfIsCurveOver_eq_add` | anthropics/fermats-last-theorem @ 6e837e753555 |
| Fr ∘ Ver = ℓ on `Pic⁰` | COMPILED from Fr surjective | `fr_mul_ver` | not in FLT |
| Fr surjective on `Pic⁰` | COMPILED (2026-11-07, `FrSurjectiveFromFLT.lean`) | `frE_surjective` | FLT `frobOnPlacesGeomLevel_bijective`, `degree_frobeniusPushforwardGeomLevel` |
| Tate realization ρ : End(Pic⁰) →+* End_ℂ V, V finite-dimensional | CITED | `ρ` | — |
| `ESWeilDatum` from FLT's maps; Ramanujan for ρ T | COMPILED | `test_ramanujan_of_flt` | — |
| Brandt half from φ | COMPILED | `brandtHalf_of_embedding` | — |
| φ: the Brandt cusp module as the character group of the toric reduction of J₀(q) at q, Hecke-equivariantly inside the Tate module (= that of J₀(q) mod ℓ, good reduction at ℓ ≠ q) | **OPEN** | — | Deuring, Eichler, Ribet. FLT takes the Deuring bijection `ClassSet ≃ ssPlaces` as a hypothesis (`e`, `he` of `ssFrobMatrixC_apply_eq_classSetHeckeMatrix…`) and has no character group; AxiomMath/Weil has no modular curves; the thesis has `axiom jacquet_langlands`, `axiom brandt_eq_newform_hecke` and the structure `NormalizedHeckeLift` ("no existence claim") |
| `EichlerCorrespondence` ⇒ Hodge hypothesis at every level | SEALED | `RH.EsTower.pencil_hodge_of_eichler` (also `ramanujan_of_eichler`, `pencil_of_eichler`, `lap_gap_of_eichler`) | — |

What exists level by level instead: the FillM8 `LevelBundle` certificates (about 60 prime levels, `decide +kernel`) and the
167 nodes (`brandt167_ramanujan`, `brandt167_eq_card_isoNbr`, `ssJ_frob167`). The chain above replaces them by one argument.

## The short route (2026-11-07, `RamanujanFromPointCount.lean`, COMPILED)

`test_ramanujan_of_pointCount` drops `ρ`, `φ`, `Pic⁰` and the Weil pairing: from AxiomMath's `weil_conjectures` for
`X = X₀(q) mod ℓ` and one CITED point count, `#X(𝔽_{ℓ^m}) = 1 + ℓ^m − ∑_λ (α_λ^m + β_λ^m)` over the cusp eigenvalues
`λ = α_λ + β_λ` (`α_λ β_λ = ℓ`) of `B_ℓ(q)`, Deligne's Lemme 1.5.2 gives `|λ| ≤ 2√ℓ` for every cusp eigenvalue, every
`q`, every `ℓ ≠ q`. `EichlerCorrespondence` is equivalent to that bound (a two-dimensional `ESWeilDatum` with
`Fr = diag(α, ᾱ)` realizes any `λ` with `λ² ≤ 4ℓ`: COMPILED, `EichlerFromRamanujan.lean`, `exists_datum`,
`eichlerCorrespondence_of_ramanujan`, `test_hodge_of_ramanujan` into the sealed `pencil_hodge_of_eichler`). So the whole of the Brandt side is one CITED
input, the point count, plus the CITED scheme `X₀(q)` over `𝔽_ℓ` (smooth, proper, geometrically irreducible) for `hW`.

## The point count, chased (2026-11-07)

AxiomMath's `weil_conjectures` already contains the trace formula (its point-count clause, `#X(E) = ∑ (−1)^i ∑_{A i} α^m`),
so the CITED `hLef` of `RamanujanFromPointCount.lean` says exactly: `A 1` (Frobenius on `H¹` of `X₀(q) mod ℓ`) is the
multiset of Satake pairs `{α_λ, β_λ}` of the cusp spectrum of `B_ℓ(q)`, with multiplicity. That is Eichler–Shimura on
`H¹` (FLT has it on `Pic⁰`: `eichlerShimura_special_fibre_pic0_level_of_isCurveOver`; `Pic⁰[n] ↔ H¹(μ_n)` is AxiomMath's
Kummer sequence) plus the identification of the Brandt cusp spectrum with the `T_ℓ` spectrum on `J₀(q)` (Eichler,
Jacquet–Langlands at weight 2). FLT has no trace formula, no Lefschetz count and no count of Frobenius-fixed places of a
modular curve (searched 2026-11-07). So every route to the point count ends at the same input as `φ`: the Brandt cusp
spectrum equals the `T_ℓ` spectrum on `J₀(q)`. A consistency check needing no new theory: `dim` of the Brandt cusp module
`= H(q) − 1 = g(X₀(q))`, and `card (A 1) = 2g`.

## Deuring at every level: the `ℓ ≠ q′` Brandt–Hecke match (2026-11-07, `weil_positivity/HeckeMatch.lean`)

From the paper-review session: FLT's supersingular `ℓ`-Hecke matrix equals the class-set Brandt matrix at `ℓ`, for every
`ℓ ≠ q′`, `ℓ ∤ N`, COMPILED conditionally on two OPEN lemmas, (L4) `ℓ + 1` Hecke elements in distinct cosets (local
quaternion algebra at `ℓ`) and (G) the geometric fibre count on the degeneracy roof; still hypotheses there, as in FLT's
sealed `q′` theorem: the Deuring bijection `e`, `he`, and `hα`, `hβ`. It identifies Brandt `T_ℓ` with the `ℓ`-Hecke
correspondence on supersingular places; the spectrum identity with `T_ℓ` on `J₀(q)` (above) is a further step.

### (G) chased (2026-11-07)

`ssHeckeMatrixC q′ K N ℓ hα hβ y x = ∑ᶠ W, [β W = x ∧ α W = y] · e_β(W) · f_α(W)` over the places `W` of
`charLDegeneracyRoof K N ℓ` (FLT `Def_ModularCurve_SSDegeneracyHecke.lean`). (G) splits as:
* (G1) `β` sends the roof's moduli place of `(E, C, D)` to that of `(E, C)`; (G2) `α` sends it to that of `(E/D, φ C)`.
  OPEN: FLT's only moduli-place theorem is the sealed `q′` one,
  `frobOnPlacesGeomLevel_toValuationSubring_eq_comap_moduliPlace_map_frobenius`; nothing on `restrictAlong` of a moduli place.
* (G3) every roof place over `x` is such a moduli place. OPEN.
* (G4) the weights count the `D`: `f = 1` over `K = K̄` (FLT `inertiaDegAlong_eq_one`) and `∑_{W ↦ x} e_β f_β = [roof : β base]`
  (FLT sealed `AlgebraicCurve.Place.sum_ramificationIndex_mul_inertiaDeg`); `[roof : β base] = ℓ + 1` and `e_β(W)` = the number
  of `D` with that place: OPEN.

### (G1) started (2026-11-07): the definitions

* The roof `charLDegeneracyRoof K N ℓ = K(j, j_N, j_ℓ, j_{Nℓ})` (as `LaurentSeries K`), the function field of `X₀(Nℓ)`
  (`Def_ModularCurve_CharLDegeneracyHecke.lean:216`).
* `heckeAlphaC` is the inclusion of `modularFunctionFieldC K N = K(j, j_N)`: the forgetful map `(E, C, D) ↦ (E, C)`.
* `heckeBetaC` is `qExpand ℓ`, `f(τ) ↦ f(ℓτ)`: the quotient map `(E, C, D) ↦ (E/D, φ C)`.
* Column `x` of `ssHeckeMatrixC` sums over the `β`-fibre of `x`; through the dual isogeny its places are the order-`ℓ`
  `D ⊂ E_x` with quotient `y`, matching the orientation of `GeomFibreCount`.
* `moduliPlace κ N E C : Place K (modularFunctionFieldFullC K N)` (`Def_ModularCurve_ModuliPlace.lean:333`), on a
  level-dependent full field. (G1) as a statement: the `α`-restriction of the roof place of `(E, C ⊕ D)` (the comap of
  `moduliPlace κ (N ℓ) E (C ⊕ D)` to the roof) is the comap of `moduliPlace κ N E C` to level `N`. Needs, first: the roof
  inside `modularFunctionFieldFullC K (N ℓ)`, and the two full fields compared (`FullC K N` vs `FullC K (N ℓ)`).
  Both COMPILED (`G1Fields.lean`: `roof_le_full`, `full_le_full`). Next: `moduliPlace κ (N ℓ) E (C ⊕ D)` restricted to
  `FullC K N` equals `moduliPlace κ N E C` (FLT's `moduliPlaceOfPoint` on `Gamma0Pair`, `Def_ModularCurve_ModuliPlace.lean`).
  Chased (2026-11-07): FLT has the level restriction, `ModuliTestDatum.restrictLevel`, `restrictAlong_inclusion_place`,
  `isModuliPlaceOf_restrictAlong_inclusion` (`M ∣ N`: the restriction of a datum's place is a moduli place of the point with
  generator `(N/M) • gen`; here `ℓ • gen`, which generates `C` since `ℓ ∤ N`). So (G1) = (A) a `ModuliTestDatum` for the
  level-`Nℓ` point `(E, C ⊕ D)` + that restriction + (C) uniqueness of moduli places at level `N`
  (`∀ v v', IsModuliPlaceOf x v → IsModuliPlaceOf x v' → v = v'`). (A) and (C) are OPEN in FLT: `moduliPlaceOfPoint` is a
  `Classical.choose`, `IsModuliPlaceOf` is existence of some datum, and every equality theorem
  (`moduliPlaceOfPoint_eq_of_forall_eq`, `ModuliTestDatum.moduliPlaceOfPoint_eq_place`) takes the uniqueness as a hypothesis;
  `isModuliPlaceOf_iff_eq_place` is uniqueness relative to one fixed datum only. (C) is where the moduli reading of places
  lives (and why FLT's sealed `q′` theorem takes the Deuring bijection `e`, `he` as hypotheses); it is the next target.

### Uniqueness and existence of moduli places: SEALED in FLT (corrected 2026-11-07)

An earlier version of this section said uniqueness was open and failed at supersingular points; that was wrong (a search that
missed the theorem names). FLT has, sealed, for `K` algebraically closed and `(N : K) ≠ 0`:
* `ModularCurve.eq_of_isModuliPlaceOf`: two moduli places of the same point are equal (uniqueness, every point);
* `ModularCurve.isModuliPlaceOf_nonempty`: every `ModuliPoint N K` has a moduli place (existence, (A));
* `ModularCurve.isModuliPlaceOf_map_frobenius_smul`: Frobenius carries moduli places to moduli places.
FLT's sealed `q′` theorem is proved from exactly these three (its solution, lines 151–160). In (G), `q′ ∤ N` and `ℓ ≠ q′`,
so `(Nℓ : κ) ≠ 0`: (A) and (C) hold, and (G1) holds in equality form with `moduliPlace`: obtain a datum from
`isModuliPlaceOf_nonempty` at level `Nℓ`, restrict it (`isModuliPlaceOf_restrictAlong_inclusion`, as in `G1Rel.lean`), and
conclude with `eq_of_isModuliPlaceOf` at level `N`. What remains for (G1) in Lean: the datum's level-`N` reduction point is
`(E, ℓ • gen)` (the `hx'` of `g1_rel`). The relational restatement is not needed.
(G1), equality form, the steps (2026-11-07): (i) level restriction of moduli points, `ModuliPoint (Nℓ) L → ModuliPoint N L`,
`[E, g] ↦ [E, ℓ • g]`, well defined on FLT's quotient by `Gamma0Pair.Step` (variable change `γ`, `Q.gen = k • vcInvFun γ P.gen`,
`k` coprime): needs `Point.vcInvFun γ (n • P) = n • Point.vcInvFun γ P`, which FLT does not state (no additive structure on
`vcInvFun` in `Def_WeierstrassCurve_VariableChangePointEquiv.lean`) — OPEN, the first lemma to prove; (ii) its compatibility
with `ModuliPoint.map` (FLT `mapPoint_nsmul`) and with `reduceHom` (an `AddMonoidHom`, `map_nsmul`) — gives `g1_rel`'s `hx'`;
(iii) assembly: `isModuliPlaceOf_nonempty` at level `Nℓ`, the datum, `isModuliPlaceOf_restrictAlong_inclusion`,
`eq_of_isModuliPlaceOf` at level `N`, `moduliPlace_zmultiples`.

### (G2) chased (2026-11-07)

(G2), relationally: from a level-`Nℓ` `ModuliTestDatum` `D` (generator `gen`, `D_ℓ = ⟨N • gen⟩`, `C = ⟨ℓ • gen⟩`), build a
level-`N` datum for `(E/D_ℓ, φ C)` on the same place `D.W` with `emb' = D.emb ∘ heckeBetaC`. Its fields:
* the curve: the Vélu quotient over the valuation ring with reduction the quotient of the reduction — FLT
  `WeierstrassCurve.exists_map_eq_veluQuotient_and_map_residue_eq_veluQuotient_reduceHom` (present);
* `gen' = φ(gen)` of order `N`, `reduction` the point `(E/D_ℓ, φ C)`;
* `emb_jqNFull`: `D.emb (j(dℓ τ)) = j(E/⟨(N/d) • gen⟩)` (a subgroup of order `dℓ`) must equal `j((E/D_ℓ)/⟨(N/d) • φ gen⟩)`: the
  composite-quotient identity for `cyclicQuotientJ`. FLT has `cyclicQuotientJ_map`, `_congr`, `_congr_sigma`,
  `_baseChange_map_eq_of_isAlgClosed`, `_variableChange_eq`; the composite identity was not found (OPEN).
FLT's sealed `q′` analogue is proved by existence, a transport lemma and uniqueness (above); (G2) follows the same pattern:
a transport lemma for `heckeBetaC` (the datum for `(E/D_ℓ, φ C)` above), then `eq_of_isModuliPlaceOf`.

## Where it sits on the routes

The chain supplies part (A) of the tower route (`dag/plans/2026-11-06_tower_route.md`): the per-level Hodge input of
`RH.CascadeBridge.rh_of_cascadeBridge`. Part (B), the window map `U` with `weilForm = −B(Ug, Ug)` exhausting every
photon-free window, is untouched and is, by that plan, the RH-strength step. `dag/ROUTES.md` today: no route uses an
`RH.EsTower` statement (0 of 28), and the live path's one open statement is `RH.Stitch.TransferStep.widen_core`.

Rankin test (`RankinFromDeligne.lean`): Deligne's Rankin form gives Ramanujan at a level from the dominance of
`∑_f (α_f^n + β_f^n)^{2i}` by a power-sum difference with `‖A_i‖ ≤ ℓ^{1+i}` (the H² bound of the tensor power); no node
supplies that bound; the chain above does not need it.

## Next, in order

1. φ, the one OPEN link: Deuring's bijection at every level (FLT's `e`, `he` as a theorem), the character group of the
   toric reduction of J₀(q) and its Hecke-equivariant embedding into the Tate module.
2. The CITED links, each a port or a proof: ρ (Tate module of `Pic⁰`, finite-dimensional), the
   Weil pairing on V, the Lefschetz count (AxiomMath's Kummer and trace formula; the Stacks closure first measured in full).
3. Filing: the COMPILED tests as statement nodes and the chain's door to `pencil_hodge_of_eichler` (Gate A), once 1 and 2
   are decided; the tower route's (B) is separate.

## Files

`RamanujanFromDeligne.lean`, `RankinFromDeligne.lean`, `ESWeilFromWeil.lean`, `ESWeilFromWeilKummer.lean`,
`ESWeilFromFLT.lean`, `EichlerFromFLTWeil.lean`, `BrandtHalfFromEmbedding.lean`; layouts `layout.sh` (Stacks copy + test),
`layout_flt.sh`, `layout_chain.sh` (in that order: `ESWeilFromFLT.lean`, `EichlerFromFLTWeil.lean`,
`BrandtHalfFromEmbedding.lean`). Commits `19b19453` … `b8738266`.
