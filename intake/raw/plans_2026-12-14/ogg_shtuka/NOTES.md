# ogg_shtuka — Ogg on the shtuka, in its genus and in its rings (2026-12-14)

Tom:
- "if we know what the leech lattice is and the monster group is that our rossetta stone"
- "Ogg to the shtuka"
- "we might need to use the generalizaiton past the brandt matrix it was a good guide but we have other more gernal
  methods now"
- "the rings"

**The Lean.** In the tree at `Vendor/Whole/Dec14/OggShtuka/`, namespace `RH.OggShtuka`, 45 theorems, all on the standard
axioms (`Axioms.lean`, `axioms.out`; `monsterOrder_eq` uses `propext` only):
- `OggShtuka.lean` (12 theorems);
- `OggRings.lean` (Tom: "put the rings in lean"; 8 theorems);
- `OggDeuring.lean` (Tom: "Yes, Deuring door", "is that not already there?"; 4 theorems);
- `OggAtkinLehner.lean` (Tom: "Yes, Atkin–Lehner", "Yes, prove it"; 14 theorems);
- `OggFrobInvolution.lean` and `OggFrobCD.lean` (Tom: "Yes, go after it"; 4 + 3 theorems).

**The receipts.**
- `compute/receipts/2026-12-14_ogg_shtuka`: the flip on the supersingular `j`, every prime `≤ 9999`.
- `compute/receipts/2026-12-14_ogg_rings`: the endomorphism rings, every prime `5 ≤ p ≤ 1200`.

## 1. The shtuka at its own prime (Lean, on the general genus, no Brandt matrix)

The shtuka is the gluing of the supersingular genus `RH.GluedGenus.ssGenus p K N …`. Its classes are the supersingular
places of the modular function field at level `N`, and its operator at the characteristic `p` is Frobenius on those
places (`heckeAt_ssGenus_self`). `RH.OggShtuka` reads that operator at every level `N`:

| Lean | statement |
|---|---|
| `Tp`, `Tp_eq` | `T_p := heckeAt (ssGenus p K N …) p`, as a matrix on the supersingular places (equal by `rfl`) |
| `Tp_apply` | `T_p(i, j) = 1` if Frobenius sends `i` to `j`, else `0` |
| `Tp_eq_one_iff` | `T_p = 1` exactly when Frobenius fixes every supersingular place (`FlipTrivial`) |
| `Tp_mulVec`, `flipOdd_iff` | with Frobenius the permutation `σ`, `(T_p v) i = v (σ i)`, so `T_p v = −v` iff `v (σ i) = −v i` |
| `flipOdd_eq_zero` | a trivial flip has no odd vector |
| `exists_flipOdd_iff` | with `σ` an involution, a nonzero odd vector exists exactly when the flip is not trivial |
| `Ogg` (node) | at level 1, over an algebraically closed `K` of characteristic `p`: `FlipTrivial ↔ p ∈ monsterPrimes` |
| `ogg_monster` | from the node: at a Monster prime `T_p = 1`, no odd vector |
| `ogg_not_monster`, `flipOdd_iff_not_monster` | from the node, `σ` an involution: a nonzero odd vector exactly off the Monster primes |
| `monsterOrder_eq`, `primeFactors_monsterOrder` | `|M| = 2⁴⁶·3²⁰·5⁹·7⁶·11²·13³·17·19·23·29·31·41·47·59·71`; its prime factors are `monsterPrimes` |

The node `Ogg` is classical: Ogg (1975), every supersingular `j` in `𝔽_p` iff `genus X₀(p)⁺ = 0`. Two inputs stay
hypotheses:
- **The node itself.** The record's `ssJSet` is defined by `p`-torsion. Certifying the supersingular set prime by prime
  from that definition is a project of its own.
- **Frobenius as an involution `σ` of the places.** Classically every supersingular `j` lies in `𝔽_{p²}`.

The record's `RH.MonsterFlip` computed the same flip at 23, 41 (trivial), 83 and 167 (not trivial) on Brandt data. Here
it is stated on the general genus instead, as Tom asked.

## 2. The rings (Lean, on the FLT tree's quaternion orders and endomorphism rings)

The rings are the objects of the FLT tree's Čerednik–Drinfeld theorem: maximal orders `Λ : Submodule ℤ ℍ[ℚ, a, b]`
(`IsMaximalOrder`) of the definite algebra ramified exactly at `p` (`IsDefiniteRamifiedExactlyAt a b p`), and a
supersingular curve's endomorphism ring `rationalEndSubring κ X`, matched with `Λ` by an injective ring map `θ`.

| Lean | statement |
|---|---|
| `ContainsSqrtNeg Λ p` | `∃ x ∈ Λ, x * x = −p` |
| `mul_self_eq_neg_natCast_iff`, `containsSqrtNeg_iff` | in `ℍ[ℚ, a, b]`, `x² = −p` iff `re x = 0` and `(x x̄).re = p`: a trace-zero element of reduced norm `p` (the receipt's test) |
| `EndHasSqrtNeg`, `endHasSqrtNeg_iff_containsSqrtNeg` | through `θ`, the curve's endomorphism ring has a square root of `−p` iff `Λ` does |
| `DeuringFrobenius` (node) | a supersingular curve has `j^p = j` iff its endomorphism ring contains a square root of `−p` (its Frobenius) |
| `OggRings` (node) | every maximal order of the definite algebra ramified at `p` contains `√−p` iff `p ∈ monsterPrimes` |
| `j_frob_iff_containsSqrtNeg` | from `DeuringFrobenius` and `θ`: `j(X) ∈ 𝔽_p` iff `Λ` contains `√−p` |
| `ogg_rings_monster`, `ogg_rings_not_monster` | from `OggRings`: at a Monster prime every maximal order contains `√−p`; off them one does not |
| `ogg_rings_curve` | both nodes: at a Monster prime every supersingular curve matched with a maximal order has `j ∈ 𝔽_p` |
| `flipTrivial_iff_rings` | `Ogg` and `OggRings`: the shtuka's flip at its own prime is trivial iff every maximal order contains `√−p` |

## 3. What the receipts measured (both POSITIVE)

**`ogg_shtuka`**, every prime `p ≤ 9999`:
- the flip is trivial (`n = f`) exactly at the 15 Monster primes;
- `n = genus X₀(p) + 1`;
- `(n − f)/2 = genus X₀(p)⁺`;
- for `p ≤ 600`, the Brandt matrix at `p` is the flip and `dim S₂^{w_p = +1} = (n − f)/2`;
- the root-number `−1` curves of prime conductor sit only off the Monster primes;
- the published Monster order factors with prime support `monsterPrimes`.

At 167 the odd sector is the golden pair of `RH.MonsterFlip`, two Fricke-even forms with forced central zeros.

**`ogg_rings`**, every prime `5 ≤ p ≤ 1200`: the number of endomorphism rings containing `√−p` is `f`, and all of them
contain it exactly at the Monster primes `≥ 5`. For `p ≤ 200`, the rings without `√−p` come in types of two curves, the
pairs `j, j^p`.

## 4. Open

- **The nodes.**
  - `Ogg`: the record's `ssJSet` is defined by `p`-torsion, so certifying the supersingular set needs that definition
    worked out prime by prime.
  - `OggRings`.
  - `DeuringFrobenius`: the factorisation of a degree-`p` endomorphism through Frobenius; no isogeny theory in the
    tree.
- **Frobenius as an involution of the supersingular places**: every supersingular `j` lies in `𝔽_{p²}`.
- **The flip and the rings meet through the Monster list** (`flipTrivial_iff_rings`). `OggRings` itself now follows
  from Ogg on the curves through Deuring (§5). What is left between the shtuka's places and the curves at level 1: every
  supersingular place is the moduli place of a supersingular curve, and the place determines `j`.
- **Level `N`.** The flip lemmas hold at every level (`Tp_eq_one_iff`, `exists_flipOdd_iff`). What the odd sector counts at
  level `N > 1` (the `p`-new forms of level `pN` with `w_p = +1`, through Ribet's character group) was not measured.

## 5. The Deuring door (`OggDeuring.lean`)

Tom: "Yes, Deuring door", "is that not already there?". Most of Deuring is already in the record:

| piece | where | status |
|---|---|---|
| every maximal order of `B_{p,∞}` is the endomorphism ring of a supersingular curve | `RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder` | the statement; the FLT tree proves it, and the record imports the statement (used as `hDeuring` in `brandt_ramanujan_of_flt`) |
| the class set of a maximal order ≃ the supersingular places at level 1, kernel ideals matched | `RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring` | the statement |
| Frobenius on the places of level `N` sends the place of `(W, C)` to the place of the twist `(W^{(p)}, C^{(p)})` | `ModularCurve.frobOnPlacesGeomLevel_toValuationSubring_eq_comap_moduliPlace_map_frobenius` | proved, in the tree |
| the Frobenius matrix on the places is the class-set Hecke matrix at `p` | `RH.GluedGenus.frob_eq_heckeAt_brandtGenus_vendored` (Čerednik–Drinfeld) | proved |
| Frobenius's kernel ideal is `{x ∈ Λ : p ∣ nrd x}` | `CerednikDrinfeld.image_kernelIdealSet_ratPointHom_frobenius_eq_setOf_padicValRat_nrd` | proved |

Not in the record:
- Deuring's Frobenius criterion (`DeuringFrobenius`: `j^p = j` iff the endomorphism ring contains `√−p`);
- the other half of Deuring (`DeuringEnd`: every supersingular curve's ring is a maximal order of `B_{p,∞}`).

`OggDeuring.lean` uses the record's statement as it is (`DeuringEvery` is its abbreviation):

| Lean | statement |
|---|---|
| `OggCurves` (node) | over `𝔽̄_p`, every supersingular curve has `j^p = j` iff `p ∈ monsterPrimes` (Ogg's classical form) |
| `DeuringEnd` (node) | every supersingular curve's endomorphism ring is matched onto a maximal order of the definite algebra ramified at `p` |
| `j_frobeniusTwist` | `j(W^{(p)}) = j(W)^p`: the twist that the FLT tree's Frobenius on places applies |
| `containsSqrtNeg_of_monster` | `OggCurves`, `DeuringFrobenius`, `DeuringEvery`: at a Monster prime every maximal order contains `√−p` |
| `monster_of_containsSqrtNeg` | `OggCurves`, `DeuringFrobenius`, `DeuringEnd`: if every maximal order contains `√−p`, `p` is a Monster prime |
| `oggRings_of_deuring` | the four give `OggRings`: Ogg in the rings is Ogg on the curves, through Deuring |

So `OggRings` is no longer an input of its own. It rests on:
- Ogg's classical statement;
- the record's Deuring statement;
- two pieces of Deuring the tree lacks.

## 6. Atkin–Lehner on the shtuka (`OggAtkinLehner.lean`)

Tom: "Yes, Atkin–Lehner". The FLT tree already carries the involution: `ModularCurve.SSLevelDatum p K M s` (level
`N = M s`) has the automorphism `atkinLehnerAut` of the level-`N` function field. It is given on the generators
(`IsAtkinLehnerLevelAut`: `j ↔ j(sτ)`, `j(Nτ) ↔ j(Mτ)`) and maps supersingular places to supersingular places (`stable`).
Its permutation of them is `atkinLehnerPerm`.

| Lean | statement |
|---|---|
| `atkinLehnerAut_trans_self` | the automorphism squares to the identity: the function field is `K(j, j(Nτ))` and the square fixes both generators (`IntermediateField.algHom_ext_of_eq_adjoin`) |
| `atkinLehnerPerm_involutive`, `atkinLehnerEquiv` | so its permutation of the supersingular places is an involution |
| `OrbitFlipTrivial`, `exists_invariant_odd_iff` | for a group `G` of permutations of a finite set and an involution `σ` commuting with `G`: a nonzero `G`-invariant `v` with `v ∘ σ = −v` exists iff `σ` moves some `G`-orbit off itself |
| `zpow_involution`, `mem_orbit_zpowers_iff`, `exists_invariant_odd_iff_involution` | for one involution the orbits are `{x, w x}` |
| `Tp_invariant_flipOdd_iff` | on the shtuka at level `N`: for any group of permutations of the supersingular places commuting with Frobenius, the shtuka's operator at `p` has a nonzero invariant odd vector iff Frobenius moves some orbit |
| `atkinLehnerAut_frobeniusGeomLevel`, `atkinLehnerPerm_frobOnPlaces`, `frob_comm_atkinLehnerPerm` | Atkin–Lehner commutes with Frobenius: on the function field both orders send `j ↦ j(sτ)^p` and `j(Nτ) ↦ j(Mτ)^p` (the FLT tree's `frobeniusGeomLevel_jq`, `qExpand_jqNModC_eq_pow`), so they commute on the supersingular places (Tom: "Yes, prove it") |
| `Tp_plus_flipOdd_iff` | with the FLT tree's `w_s`: a nonzero `w_s`-invariant odd vector iff some supersingular place goes neither to itself nor to its `w_s`-partner, i.e. not every supersingular point of `X₀(N)/w_s` is `𝔽_p`-rational. Its only hypothesis is Frobenius as an involution of the places |

Hypotheses left: none of Frobenius's own. The commutation with `w_s` is proved, and Frobenius as an involution of the
places is proved from the Čerednik–Drinfeld data (§7).
- The full `X₀(N)⁺` needs one `SSLevelDatum` per prime of `N`. The type `ssPlaces p (M s) K` depends on how `N` is written
  as `M s`, so several of them on one `ssPlaces p N K` need a cast. `Tp_invariant_flipOdd_iff` takes the group directly.

With these, the composite-level Ogg condition measured in `moonshine_levels` is stated on the shtuka itself: the
invariant odd sector is zero iff Frobenius fixes every Atkin–Lehner orbit.

## 7. Frobenius is an involution of the supersingular places (`OggFrobInvolution.lean`, `OggFrobCD.lean`)

Tom: "Yes, go after it". The last hypothesis of the flip theorems was Frobenius as an involution `σ` of the
supersingular places. It is proved from the rings, under the record's Čerednik–Drinfeld data, by three steps.

1. **On the class set.** If `π` normalises `U` and `π · π = c · u` with `c` a rational scalar and `u ∈ U`, then
   `classSetShift U π` squares to the identity (`classSetShift_classSetShift`). The scalar is central in the finite
   ideles (`finiteIdeleDiagonal_algebraMap_comm`).
2. **The FLT tree's uniformiser.** `QuaternionAlgebra.IsEichlerOrder.exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt`
   (proved) gives `π` for the prime where the definite algebra ramifies. It normalises the stabiliser, `π · π = p · u`,
   and the class-set Hecke matrix at `p` is the shift by `π`.
3. **To the places.** The record's Čerednik–Drinfeld theorem (proved) says the Frobenius matrix, read through the
   matching `e`, is that Hecke matrix. So Frobenius is the shift (`frob_eq_shift_of_matrix`) and an involution
   (`frob_involution_of_shift`, `frob_involution_of_cerednikDrinfeld`).

With it, the flip theorems need no hypothesis on Frobenius:
- `exists_flipOdd_iff_of_cerednikDrinfeld`: the odd sector at `X₀(N)` is nonzero iff Frobenius moves some supersingular
  place;
- `invariant_flipOdd_iff_of_cerednikDrinfeld`: for any group of permutations commuting with Frobenius (the Atkin–Lehner
  involutions), the invariant odd sector is nonzero iff Frobenius sends some place outside its orbit.

Their inputs are the Čerednik–Drinfeld data:
- the definite algebra ramified at `p`;
- a supersingular curve whose endomorphism ring is a maximal order;
- the Eichler order of level `N`;
- the matching `e` with its kernel-ideal condition.

At level 1 the record's FLT input statement `…exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`
asserts such a matching exists.
