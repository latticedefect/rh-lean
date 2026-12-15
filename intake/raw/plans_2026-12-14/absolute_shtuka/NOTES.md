# absolute_shtuka: a candidate absolute shtuka over ℚ, assembled from the tree (2026-12-14)

Tom, 2026-12-14: "find the absolute shtuka". The note he pasted calls abc–Mordell–Szpiro–Vojta a framework that compares
adelic lattices across places, allows controlled modifications at bad primes, and balances a global degree by the product
formula. It says that is "structurally reminiscent of shtukas" and that no clean definition of an "absolute shtuka" has
been published. Standing rule: "put it all in the tree".

**This is a candidate definition, built from pieces the tree already has. It is not a published definition and not a
known one.** Every instance below is a theorem about the definition as written here. None of it shows the definition is
the right one.

The Lean is in the tree: `Vendor/Whole/Dec14/AbsoluteShtuka/AbsoluteShtuka.lean`, module
`Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka`, namespace `RH.AbsoluteShtuka`, 1168 lines. Pin: rh-lean's (Lean
v4.33.1, Mathlib `0df444a`). It was built with `lake build Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka`. It is not
yet in `Vendor.lean`: the parent session runs `mk_roots.sh`. `Axioms.lean` in this folder prints the axioms of all 76
theorems into `axioms.out`. 74 depend on `[propext, Classical.choice, Quot.sound]` and 2 on `[propext, Quot.sound]`.
There is no `sorry`, no `native_decide` and no new axiom. `decide +kernel` is used once, in `ones_mem_cA`.

## Sources (file:line)

| What | Where |
|---|---|
| `Shtuka k`, `photonCount`, `photonCount_isotropic`, `shtukaOne` | `Vendor/Whole/Dec13/ShtukaRungs/ShtukaFamily.lean:181, 155, 166, 188` |
| `GluedGenus`, `heckeAt`, `HasGaloisRep`, `GlobalHolonomy`, `e8Neighbours`, `rank8` | `Definitions/Def_U64_GluedGenus.lean:140, 173, 286, 305, 318, 330` |
| `globalHolonomy_rank8` (proved) | `Theorems/Thm_RH_GluedGenus_globalHolonomy_rank8.lean:17` |
| `frob_eq_shift_of_matrix`, `classSetShift_classSetShift` | `Vendor/Whole/Dec14/OggShtuka/OggFrobInvolution.lean:108, 52` |
| `frob_involution_of_cerednikDrinfeld` (the pattern for discharging the CD identities) | `Vendor/Whole/Dec14/OggShtuka/OggFrobCD.lean:39` |
| The record's Čerednik–Drinfeld theorem; the Eichler-order prime-Hecke theorem | `Vendor/FLT/Theorems/Thm_CerednikDrinfeld_ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace.lean`, `Vendor/FLT/Theorems/Thm_QuaternionAlgebra_IsEichlerOrder_exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt.lean` |
| `freyAB`, `freyAB_Δ`, `freyDiscSzpiro` | `Vendor/Whole/Dec14/FreyStitch/FreyStitch.lean:32, 35, 164` |
| `freyPackage_szpiro`, `conductor_freyCurve`, `dvd_freyΔ_iff`, `freyCurveInt_Δ_ne_zero` | `Vendor/Whole/Dec14/FreyStitch/Conductor.lean:579, 430, 325, 516` |
| `logarithmicRadical_rat`, `abc_iff_height_rat` | `Vendor/Whole/Dec14/AbcRow/AbcHeight.lean:130, 255` |
| OpenAI's abc, `RH.AbcRow.conjecture` | `Vendor/Whole/Dec14/AbcRow/AbcWire.lean:30` |
| `lam`, `lam_three`, `lam_even`, `mem_lam_iff` | `Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean:792, 801, 852, 864` |
| `cA` (the tree's E8), `constructionA_e8` (`cA` with `½ x·y` is isometric to the E8 Cartan form) | `Vendor/Whole/Dec12/OpenaiErh/ConstructionE8.lean:51, 160` |
| Mathlib: `ZLattice.covolume_div_covolume_eq_relIndex`, `Real.log_nat_eq_sum_factorization`, `Nat.sum_four_squares`, `AddSubgroup.relIndex`, `Int.index_zmultiples`, `AddSubgroup.index_comap_of_surjective`, `AddSubgroup.nsmul_relIndex_mem` | `Mathlib/Algebra/Module/ZLattice/Covolume.lean:148`, `Mathlib/Analysis/SpecialFunctions/Log/Basic.lean:431`, `Mathlib/NumberTheory/SumFourSquares.lean:199`, `Mathlib/GroupTheory/Index.lean`, `Mathlib/Data/ZMod/QuotientGroup.lean:48` |

Mathlib has no Kneser neighbours and no lattice discriminants over ℚ. `relIndex` and the covolume/index theorem are what it
offers.

## The definition

1. **The bundle and its modification** (`LegModification V`, line 86). Two lattices `L` and `L'` (subgroups of `V`), and
   a finite set `legs` of primes. `M = L ⊓ L'` has finite index in both, and every prime of `[L : M]` and of `[L' : M]` is
   a leg. In the instances `V` is a rational quadratic space: the form is the metric at ∞, and `L` is the integral
   structure at each `p`.
2. **Agreement off the legs** (`agree_off_legs`, 179). For a prime `p` that is not a leg, `L ⊗ ℤ_(p) = L' ⊗ ℤ_(p)`. Here
   `localize L p` is the set of `x` with `m • x ∈ L` for some `m` prime to `p`.
3. **Degree and the product formula.** `localDeg N p = v_p(N) log p`. For the two indices,
   `log [L : M] = Σ_{p ∈ legs} v_p [L : M] log p`, and the same for `[L' : M]` (`log_down`, `log_up`). The change of
   degree `log [L' : M] − log [L : M]` is a sum of local terms over the legs (`degChange_eq_sum`). The degree condition is
   `Balanced`: the local terms agree at every prime. That holds exactly when the two indices are equal
   (`balanced_iff`), and exactly when the change of degree is 0 (`balanced_iff_degChange`). At ∞, for real lattices,
   `log covol L₁ − log covol L₂` is the same sum of local terms (`log_covolume_sub`, from Mathlib's covolume/index
   theorem).
4. **The moduli and the Frobenius equation** (`LegModuli`, 650). The moduli are classes, a rank, and one-leg Hecke counts
   `hecke p i j`. The equation comes in two forms:
   - Drinfeld–Lafforgue form, `FrobeniusEquation`: every Hecke eigensystem is the Frobenius traces of a continuous
     `ℓ`-adic representation of `Gal(ℚ̄/ℚ)` of the given rank. It uses the tree's `HasGaloisRep`, so the Galois group and
     the arithmetic Frobenius elements are Mathlib's real ones. For a glued genus this is exactly `GlobalHolonomy`
     (`frobeniusEquation_ofGenus`, `Iff.rfl`).
   - Čerednik–Drinfeld form, `PointFrobeniusAt`: through an injection into a set of points, the one-leg modification at
     `p` is a single class `τ i`, and a map `Φ` of the points equals `τ`. **On abstract `Φ` this predicate is weak**:
     you can always choose `Φ` to be `τ`. Its content is the instance, where `Φ` is the geometric Frobenius
     `frobOnPlacesGeomLevel` of the supersingular places.
5. **`AbsShtuka V`** (709): a `LegModification` with exactly one leg and its degree balanced, a moduli in which `L'` is
   counted among the one-leg modifications of `L` at the leg, and the Frobenius equation in Drinfeld–Lafforgue form.

The ask's five items map like this: (1) bundle = `LegModification`; (2) legs = `legs` plus `agree_off_legs`;
(3) degree = `localDeg`, `degChange_eq_sum`, `Balanced`; (4) Frobenius = `FrobeniusEquation` / `PointFrobeniusAt`;
(5) the abc side = `frey_szpiro_legs`.

## Theorem table (76 theorems)

| Theorem(s) | Statement |
|---|---|
| `localDeg_eq_zero`, `log_eq_sum_localDeg`, `localDeg_eq_iff` | the product formula for an integer: `log N = Σ_{p ∈ S} v_p(N) log p` for every `S ⊇ primes(N)`; at a prime, equal local degrees ⇔ equal valuations |
| `LegModification.log_down`, `log_up`, `degChange_eq_sum`, `localDeg_off_legs` | each index is the sum of its local terms over the legs; the change of degree is a sum over the legs; both terms vanish off the legs |
| `LegModification.balanced_iff`, `balanced_iff_degChange` | balanced prime by prime ⇔ `[L : M] = [L' : M]` ⇔ change of degree `0` |
| `localize_mono`, `localize_eq_of_relIndex`, `LegModification.agree_off_legs` | a sublattice of index prime to `p` has the same lattice at `p`; `L` and `L'` agree at every non-leg prime |
| `log_covolume_sub` | for real lattices `L₁ ≤ L₂`: `log covol L₁ − log covol L₂ = Σ_p v_p [L₂ : L₁] log p` |
| `liftInt_spec`, `index_eq_of_comap` | helpers: an integer-valued map to ℚ as a map to ℤ; a surjection to ℤ with `H` the preimage of `pℤ` gives `[G : H] = p` |
| `KneserData.p_ne_zero`, `B_w_left`, `B_w_right`, `v_mem_M`, `M_le_L`, `M_le_L'`, `w_mem_L'`, `mem_L'_iff`, `B_v_y`, `B_comb_y`, `zsmul_w`, `mem_M_of_int`, `psiDown_spec`, `psiDown_surjective`, `int_up`, `psiUp_spec`, `psiUp_surjective`, `down_eq`, `up_eq` | the steps of Kneser's construction |
| `KneserData.inf_eq` | `L ⊓ L' = M` |
| `KneserData.relIndex_down`, `relIndex_up` | `[L : M] = p`, `[L' : M] = p` |
| `KneserData.integral_L'`, `even_L'` | `L'` is integral and even |
| **`KneserData.kneser_shtuka`** (instance A, general) | for any integral even `L` with a symmetric form `B`, any `v ∈ L` with `B(v,v) ∈ 2p²ℤ` and any `y ∈ L` with `B(y,v) = 1`: legs `{p}`, both indices `p`, balanced, change 0, `L ⊓ L' = M`, `L'` integral and even |
| `halfDot_apply`, `halfDot_symm`, `castVec_dot`, `halfDot_castVec`, `cA_even`, `e8_integral`, `e8_even`, `two_smul_mem_cA`, `ones_mem_cA`, `exists_fourSq`, `fourSq_spec`, `e8V_mem`, `e8Y_mem`, `e8_yv`, `e8_vv` | E8 (`cA` in ℚ⁸, `½ x·y`) is integral and even. At every prime there are explicit `v`, `y`: `v = (3,1,…,1)`, `y = (0,2,0,…)` at `p = 2`; at odd `p`, `v = 2(1, 2f₀, 2f₁, 2f₂, 2f₃, 0, 0, 0)` and `y = (1 − 2Σfᵢ, 1, …, 1)`, where Lagrange's four squares give `Σfᵢ² = (p² − 1)/4`. Then `y·v = 2` and `v·v = 4p²` |
| `frobeniusEquation_ofGenus` | for a genus, the Frobenius equation is `GlobalHolonomy` |
| `legCount_shtuka` | every class of a member `S : Shtuka k` has `photonCount (8k) p` one-leg modifications at `p` |
| `AbsShtuka.balanced_legs` | an absolute shtuka's degree is balanced prime by prime, and its change is 0 |
| `e8Neighbours_pos`, `e8Shtuka_eq_ofShtuka` | `e8Neighbours p > 0`; E8's shtuka is `ofShtuka` on the family's member `k = 1` |
| **`cd_frobenius`** (instance C) | if Čerednik–Drinfeld's matrix identity holds at `p` and the class-set Hecke matrix there is the shift matrix of `π`, then on the class-set moduli the one-leg modification at `p` is `c ↦ c·π`, and the geometric Frobenius of the supersingular places sends the place of `c` to the place of `c·π` |
| **`cd_frobenius_of_cerednikDrinfeld`** (instance C, from the CD data) | the same with both matrix identities discharged by the record's CD theorem and the Eichler-order prime-Hecke theorem, with `T ℓ = primeHeckeSet R ℓ` at every `ℓ` |
| `two_dvd_abc`, `abc_ne_zero`, `primeFactors_disc` | `2 ∣ ABC` whenever `A + B = C`; the primes of `16(ABC)²` are the primes of `ABC` |
| `freyMod_down`, `freyMod_up`, `freyMod_legs` | the Frey modification `Δℤ ⊆ ℤ`: `[L : M] = 1`, `[L' : M] = 16(ABC)² = |Δ|`, and the legs are exactly the primes of `|Δ|` |
| `freyMod_degChange`, `freyMod_product_formula` | change of degree `= log |Δ(E_{A,B})| = Σ_{p ∣ ABC} v_p(Δ) log p` |
| `freyMod_not_balanced` | the Frey modification is never balanced |
| `log_radical`, `legWeight_eq_logarithmicRadical` | `log rad n = Σ_{p ∣ n} log p`; the leg weight `Σ_{legs} log p` is Alpöge's `logarithmicRadical (A/C)` |
| **`frey_szpiro_legs`** (instance D) | for each `ε > 0` there is one `K > 0` such that every coprime positive `A + B = C` has change of degree `≤ (6 + ε) Σ_{legs} log p + log K` |
| `freyPackage_szpiro_legs` (instance D, true conductor) | the same for the FLT tree's Frey packages, with `log N` (Alpöge's conductor) `= Σ_{legs} log p` |
| **`absolute_shtuka`** (capstone) | (A) E8's Kneser step at every prime; (A+B) `e8Shtuka p` is an `AbsShtuka` with moduli `rank8` and Frobenius equation, no hypothesis; (B) for every `Shtuka k`: Frobenius equation ⇔ `GlobalHolonomy`, row count = `photonCount`, and with `GlobalHolonomy` and a class map every Kneser step gives an `AbsShtuka`; the isotropic count `photonCount_isotropic`; (C) `cd_frobenius`; (D) the Frey modification: legs = primes of `|Δ|` = primes of `ABC`, change `= log |Δ| =` sum of local terms, never balanced, leg weight = `logarithmicRadical (A/C)`, Szpiro bound |

## Proved, hypothesis, identification

**Proved with no hypothesis:**
- the product formula and the degree lemmas;
- agreement off the legs;
- Kneser's step for any integral even lattice, given `v` and `y`;
- E8's Kneser step at every prime;
- `e8Shtuka p`: a full `AbsShtuka` at every prime, with the Frobenius equation `globalHolonomy_rank8`, which is proved in the tree;
- the row count `photonCount` for every `Shtuka k`;
- the Frey modification and Szpiro in leg form;
- the leg weight = Alpöge's logarithmic radical.

Szpiro comes from `RH.AbcRow.conjecture`, OpenAI's abc as the tree proves it. `axioms.out` shows standard axioms only.

**Hypotheses:**
- `GlobalHolonomy S.G` for `Shtuka k`, `k ≥ 2`. It is open in general. For `k = 2` the tree has it given `DeligneDelta` (`shtuka_two`).
- In `ofShtuka`, the class map `cls` and `0 < S.G.nbr p (cls L) (cls L')`. `GluedGenus` holds counts, not lattices, so the
  tree has no map from a lattice to its class. Saying that a Kneser neighbour is a counted neighbour is an
  identification, not a theorem. At rank 8 it is harmless: there is one class, and `nbr = e8Neighbours > 0`.
- In `cd_frobenius`, the CD matrix identity `hCD` and the shift form `hT`. Both are discharged in
  `cd_frobenius_of_cerednikDrinfeld` from the record's CD data, which are themselves hypotheses:
  - the definite algebra ramified exactly at `q'`;
  - a supersingular `X₁` with `End = Λ₁`;
  - the Eichler order;
  - the matching `e` with its compatibility `he`;
  - `KroneckerCongruence q' data`;
  - `[Fintype (ssPlaces …)]`.
- In `KneserData`, primitivity of `v` is replaced by "some `y ∈ L` has `B(y, v) = 1`". For unimodular `L` the two are
  equivalent, but that equivalence is not proved. For E8, `y` is explicit.

**Identifications and readings, not proved:**
- `photonCount (8k) p` as "the number of one-leg modifications at `p`". What is proved: `photonCount` counts the isotropic
  lines of the split space of dimension `2(m+1)` over `F_p` (`photonCount_isotropic`), and it is the row sum of the
  genus (the `kneser` field). Kneser's bijection (neighbours of `L` ↔ isotropic lines of `L/pL`) and `L/pL ≅` the split
  space are cited, not proved.
- `L'` unimodular. Only "integral, even, same index as `L`" is proved. With equal indices, `det L' = det L` is the usual
  consequence, but there is no discriminant in the file. That the E8 neighbour is again isometric to E8 (the rank-8
  genus has one class) is cited.
- Index as covolume ratio. In ℚⁿ and ℤ the index stands in for the covolume ratio. `log_covolume_sub` proves the
  archimedean form only for real `ZLattice`s, and the instances are not carried over to ℝⁿ.
- `cdModuli.rank = 2`. This is the dimension of the Galois representations of the eigenforms (Eichler–Shimura, not
  wired). The pointwise form does not use it.
- `freyPackage_szpiro_legs` is vacuous: a Frey package is a solution of `aᵖ + bᵖ = cᵖ` with `p ≥ 5`, and by Wiles there
  are none. `frey_szpiro_legs` (any coprime `A + B = C`) is the form with content.

## What is missing, and what fails

- **D is not an absolute shtuka.** The Frey modification is never balanced (`freyMod_not_balanced`). It shares the
  `LegModification` with A. In place of the balance it satisfies Szpiro's inequality at the legs. "A to D on one
  structure" means the shared modification and degree. It does not mean D is an `AbsShtuka`.
- **C is wired only at the moduli level.** The lattice-level picture is a right ideal `I` and the shift `I ↦ Iπ`. That is
  not built. Right multiplication by `π` has determinant `nrd(π)² = q'²`, so `[I : Iπ] = q'²` and `[Iπ : Iπ] = 1`. This
  is standard but not proved here. So the CD shift is *not* a balanced modification at a fixed metric. Rescaling by
  `ℚ×` changes the degree of a rank-4 lattice by multiples of `4 log q'`, so it cannot fix the remaining `2 log q'`. As
  written, the definition does not contain C at the lattice level. The likely fix is to let the metric at ∞ change too
  (∞ as a leg; `π` is a similitude with factor `q'`), as the Frobenius twist does over a function field. Not done.
- **One leg only.** `AbsShtuka` has one leg. A version with several legs needs the composite Hecke correspondence over
  the legs, and that is not built. Within one leg, `AbsShtuka` allows equal indices `p^k` for any `k`, but `hecke p`
  counts one-step (`k = 1`) neighbours. A modification with `k ≥ 2` would need the counts of `T_{p^k}`, which are not in
  `LegModuli`. Every instance built here has `k = 1`.
- **No numerical receipt was run.** There are no numbers on the record from this folder.

## Tests of the definition (statements it predicts that are not instances)

1. **CD at the lattice level** (the sharpest test, and the definition fails it as written). The definition predicts that
   the Čerednik–Drinfeld Frobenius, as a modification of ideals, is balanced. Compute `[I : I ⊓ Iπ]` and
   `[Iπ : I ⊓ Iπ]` for the Hurwitz order and `π = 1 + i` at `q' = 2`. The standard answer is `4` and `1`. That fails
   the prediction unless ∞ is a leg. A Lean proof of the index, `det(x ↦ xπ) = nrd(π)²` on `ℍ[ℚ, a, b]`, would put this
   on the record.
2. **Two steps at one leg.** The Frobenius equation here constrains only the one-step operators `T_p`. Drinfeld–Lafforgue
   ask for the whole local Hecke algebra at a leg. Extended that way, the definition predicts that the balanced
   modifications of E8 with `L/M ≅ (ℤ/p)²` are counted by the Satake polynomial of `R_8`'s Frobenius eigenvalues
   `1, p, …, p⁶, p³` that belongs to that double coset. The direct count is the isotropic planes of the split
   8-dimensional `F_p`-space. If the two agree at `p = 2, 3, 5`, the extended definition passes a check it was not built
   to pass. Not run.
3. **The one-leg count.** The moduli say that E8 has `photonCount 8 2 = 135` one-leg modifications at `2`. Enumerate the
   even unimodular `L'` with `[L : L ⊓ L'] = [L' : L ⊓ L'] = 2` for `L = E8` (through the 255 index-2 sublattices) and
   compare. This tests the identification "Kneser neighbour = counted modification", which is cited, not proved. Not
   run.
