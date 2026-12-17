# cd_data: what discharging the Čerednik–Drinfeld data at 2, 3, 5, 7, 13 takes (2026-12-15)

Tom: "Yes, look at it", about discharging the Čerednik–Drinfeld data that `RH.CdBalance.cd_ss_shtuka` and
`cd_ss_shtuka_ramanujan` (`Vendor/Whole/Dec14/CdBalance/CdSSGenus.lean`) take as hypotheses, at the five
class-number-one primes. This is a reading of the record and of OpenAI's `openai/math`; no Lean is added.

**Read:**
- `cd_ss_shtuka`, `cd_ss_shtuka_ramanujan`, and `cd_frobenius_global_of_cerednikDrinfeld` (`CdGlobal.lean`).
- `IsDefiniteRamifiedExactlyAt` (`Vendor/FLT/Definitions/Def_QuaternionAlgebra_EichlerOrder.lean`), `ModularPolynomialData`
  (`Def_ModularCurve_X0.lean`), `KroneckerCongruence` (`Def_ModularCurve_KroneckerTransport.lean`).
- The FLT input statements `Definitions/Def_U64_{CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring,
  WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder, ModularCurve_kroneckerCongruence,
  ModularCurve_heckeAlphaCIntegral_unconditional, ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces}.lean`.
- The headers of `OggDeuring.lean`, `OggRings.lean`, `CMFrobFixed.lean`.
- A grep of the tree and intake for every theorem that concludes `IsDefiniteRamifiedExactlyAt`.
- From `openai/math` `lean/OAI/NumberTheory/Quaternion/Arithmetic/`: the statements of `SplitCriterion`,
  `LocalBinaryNorm`, `QuadraticNewton`, `LocalModel`, `AlmostAllNorm`, `SplitAdeles`.

**Not read:** the proofs of those OpenAI files, the rest of their 230 quaternion files, the FLT tree's own proofs of its
statements, and the `IsModuliPlaceOf` theorems beyond their names.

## The hypotheses, one by one

| hypothesis | what it says | kind | status |
|---|---|---|---|
| `γ`, `hq`, `hγ` | a global `γ`, `nrd γ = q'`, `γR` the prime above `q'` | quaternion, proved | `gamma_two` … `gamma_thirteen`, unconditional |
| `v`, `hRv` | generators of the order | quaternion, proved | `span_v13`, `span_vLam1`, `span_vLam0`, `hurwitzOrder_eq_span` |
| `Λ₁`, `hΛ₁` | a maximal order | quaternion, proved | `isMaximalOrder_hurwitzOrder`, `isMaximalOrder_Lam1_vendored`, `isMaximalOrder_Lam0`, `isMaximalOrder_O13` |
| `N = 1`, `m`, `hm₁`, `hmN`, `hm`, `R`, `hR`, `hRN` | the Eichler order of level `N` | level-one bookkeeping | expected immediate with `m = 1`, `R = Λ₁` (`conjByFiniteIdele Λ 1 = Λ`, `1` in the box, `relIndex_self`); **not written** |
| **`hdef : IsDefiniteRamifiedExactlyAt a b q'`** | `a < 0`, `b < 0`, and at every finite place `v`, `ℍ ⊗ ℚ_v` is a division algebra exactly when `v = q'` | **quaternion, local** | **proved at the five algebras** (`RH.CdData.isDefiniteRamifiedExactlyAt_two` … `_thirteen`, below). Before that no instance was proved in the record or the FLT tree, which only used it as a hypothesis, and none was found in OpenAI's statement list |
| `X₁`, `hss`, `θ₁`, `hθ₁`, `hθ₁Λ` | a supersingular curve whose endomorphism ring is `Λ₁` (Deuring) | FLT statement | `RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder`, imported as a `Prop`; its input is `hdef` |
| `e`, `he` | the matching `ClassSet ≃ ssPlaces`, with the moduli-place condition the Čerednik–Drinfeld theorem needs | FLT statement plus a **bridge**, **bridge proved** (`RH.CdData.he_of_matching`, below) | the FLT input `CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring` gives `e` at level one, but in **kernel-ideal / `j`-invariant form**, not the moduli-place form `he`. A bridge was needed, through the FLT tree's `IsModuliPlaceOf` theorems (`eq_of_isModuliPlaceOf`, `isModuliPlaceOf_nonempty`, `IsModuliPlaceOf_mem_toValuationSubring_of_isIntegral_jModElt`). It also needs `Fintype (ClassSet …)`, which at class number one follows from `classNumberOne_two`/`_three` (open at `5, 7, 13`) |
| `data`, `hKr` | the modular polynomial `Φ_{q'}` and Kronecker's congruence | FLT theorems and statements | existence in the tree: `ModularCurve.PhiGen_exists_modularPolynomialData_coeff_eq`, `exists_modularPolynomialData_evalSymm` (`Vendor/FLT/Theorems`). Kronecker: `ModularCurve_kroneckerCongruence`, an FLT statement covering every `data` |
| `hlegs`, `hw` | integrality of the two degeneracy maps; positive widths | FLT statements | `ModularCurve_heckeAlphaCIntegral_unconditional`, `…BetaC…`, `ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces` |
| the 19 inputs of `ramanujan_ssGenus` | the FLT tree's statements behind `ramanujan_every_level` | FLT statements | imported, as everywhere in the record |
| `A`, `hA`, and the residue-field instances | a valuation ring of `ℚ̄` over `q'`; `κ` algebraically closed of characteristic `q'` | standard plus an FLT statement | `ValuationSubring_isAlgClosed_residueField_of_isAlgClosed` (FLT statement) |

So, apart from the FLT tree's statements (which the record treats as proved in the FLT tree and imports as `Prop`s):
- **`IsDefiniteRamifiedExactlyAt`** was the only quaternion-side fact nothing proved; it is now proved at the five algebras.
- **The `he` bridge** was the only missing join between FLT statements; it is now proved (`he_of_matching`).
- **The level-one bookkeeping** is unwritten.

## `IsDefiniteRamifiedExactlyAt` at the five algebras

For each algebra `ℍ[ℚ, a, b]` it needs three things.
1. **At `v = q'`: a division algebra.** Every nonzero `x ∈ ℍ ⊗ ℚ_{q'}` is a unit.
   - Its inverse is `x̄ / nrd x` once `nrd x ≠ 0`.
   - `nrd` is anisotropic over `ℚ_{q'}` by a valuation-parity argument and one non-residue mod `q'`. These are the same
     non-residues used for maximality: `−1` mod `3, 7`; `−3` mod `5`; `−2` mod `13`. At `q' = 2` the Hurwitz case is
     the sum of four squares mod 8.
2. **At `v ∤ 2abq'`: split.** There is a nonzero element of norm zero, hence a non-unit. The norm equation is solvable
   mod `v` (Chevalley–Warning, or a binary norm onto `𝔽_v`) and lifts by Hensel.
   - OpenAI has these pieces: `LocalBinaryNorm.local_binary_norm_surjective`, `NormResidueField.unit_binary_norm_surjective`,
     `QuadraticNewton` (lifting), `SplitCriterion.quaternion_zero_norm_implies_splitting_equation` and
     `quaternion_norm_anisotropic_of_no_splitting_equation`.
   - Their `AlmostAllNorm.eventually_quaternion_splitting_norm_equation` states it for cofinitely many places without
     naming the finite set. The underlying residue-field lemma has the explicit condition (`a`, `b`, `2` units at `v`).
3. **At the finitely many `v | 2ab` with `v ≠ q'`: split, by an explicit `v`-adic solution.**

   | algebra | `q'` | places `v` dividing `2ab` other than `q'` |
   |---|---|---|
   | `(−1, −1)` | 2 | none |
   | `(−1, −3)` | 3 | `2` |
   | `(−3, −5)` | 5 | `2`, `3` |
   | `(−1, −7)` | 7 | `2` |
   | `(−2, −13)` | 13 | `2` |

   At `v = 2` the solution is found mod `8` and lifted, as in the classical Hilbert-symbol computation.

Under all three sits the identification `ℍ[ℚ, a, b] ⊗[ℚ] ℚ_v ≃ ℍ[ℚ_v, a, b]`, so that units can be read through `nrd`
and coordinates. OpenAI's `LocalModel` works with `ℍ[K, a, b]` over a local field `K`; that identification for FLT's
`adicCompletion` tensor was not found in the record or in their statement list.

## Recommended order
1. **The level-one specialization of `cd_ss_shtuka`** (`m = 1`, `R = Λ₁`, `N = 1`): bookkeeping. It removes eight
   hypotheses.
2. **`IsDefiniteRamifiedExactlyAt` at the five algebras.** This is the real content:
   - the base-change identification;
   - division at `q'` from the non-residues already in the record;
   - generic splitting by Hensel, porting OpenAI's local norm pieces (closure only);
   - the explicit `2`-adic (and, for `(−3, −5)`, `3`-adic) solutions.
3. **The `he` bridge** from FLT's level-one matching statement to the moduli-place form, through `IsModuliPlaceOf`.

After 1–3, `cd_ss_shtuka_ramanujan` at `2, 3, 5, 7, 13` has only the FLT tree's own statements as hypotheses.

## Done (Tom: "Yes, start it")

**1. Level one** (`RH.CdBalance.cd_ss_shtuka_ramanujan_maximal`, in `CdSSGenus.lean`). `cd_ss_shtuka_ramanujan` with
`m = 1`, `R = Λ₁`, `N = 1`.
- `conjByFiniteIdele_one`: the conjugate of a lattice by the idele `1` is the lattice.
- `one_mem_finiteAdeleBox`: `1` lies in the adelic box of an order.
- The index condition is `relIndex_self`.
- The eight Eichler-order hypotheses (`m`, `hm₁`, `hmN`, `hm`, `R`, `hR`, `hRN`, `hq'N`) are gone. `he` is stated with
  `ofFiniteIdele Λ₁ x` (no `· m`).

**2. `IsDefiniteRamifiedExactlyAt` reduced to the reduced norm** (`Vendor/Whole/Dec15/CdData/LocalDivision.lean`,
namespace `RH.CdData`, 14 theorems, standard axioms, `Axioms.lean`, `axioms.out`):

| theorem | statement |
|---|---|
| `nrd_eq`, `coe_eq_mk`, `mul_star_eq_nrd`, `star_mul_eq_nrd` | over a field `K`: `y ȳ = ȳ y = nrd y` |
| **`isUnit_iff_nrd_ne_zero`** | in `ℍ[K, a, b]`, `y` is a unit exactly when `nrd y ≠ 0` |
| `rat_smul_mk`, `smul_one_eq`, `algebraMap_rat_eq` | the rational action on `ℍ[K, a, b]` in coordinates |
| `localBasis`, `toLocal`, `fromLocal`, `toLocal_tmul`, `toLocal_fromLocal`, `fromLocal_toLocal`, `toLocalEquiv` | **base change** `ℍ[ℚ, a, b] ⊗[ℚ] K ≃+* ℍ[K, a, b]` (Mathlib's `QuaternionAlgebra.Basis.liftHom` and `Algebra.TensorProduct.lift`, with an explicit inverse on coordinates) |
| **`forall_isUnit_tensor_iff`** | every nonzero element of `ℍ[ℚ, a, b] ⊗[ℚ] K` is a unit exactly when `nrd` has no nonzero zero over `K` |
| **`isDefiniteRamifiedExactlyAt_iff`** | `IsDefiniteRamifiedExactlyAt a b q` holds exactly when `a < 0`, `b < 0`, and at every finite place `v`, `nrd` is anisotropic over `ℚ_v` exactly when `v` is `q` |

The local computations that remained after step 2 are done in the next section.

## Done (Tom: "Yes, start them"): the local computations, `hdef` at the five algebras

Five modules in `Vendor/Whole/Dec15/CdData/`, namespace `RH.CdData`, 42 theorems, standard axioms (`Axioms.lean`,
`axioms.out`). Everything is done in `ℚ_p` with `PadicInt`, Mathlib's `hensels_lemma` and
`Rat.HeightOneSpectrum.adicCompletion.padicEquiv`. Nothing from OpenAI's tree was ported: their local pieces are over
general local fields, and over `ℚ_p` the Mathlib API was enough.

**`LocalForms`: places are primes, and the tools.**

| theorem | statement |
|---|---|
| `Aniso`, `aniso_iff_coords` | `nrd` on `ℍ[K, a, b]` has no nonzero zero; in coordinates, `x₀² − a x₁² − b x₂² + ab x₃² = 0` only at `0` |
| `aniso_map` | anisotropy is invariant under a field isomorphism |
| `mem_asIdeal_iff` | a finite place `v` of `ℚ` contains the prime `q` exactly when its prime `primesEquiv v` is `q` |
| `aniso_adicCompletion_iff` | anisotropy over `v.adicCompletion ℚ` is anisotropy over `ℚ_p`, `p = primesEquiv v` |
| `exists_sq_eq_of_norm` | Hensel: `r ∈ ℤ_p` with `‖a² − r‖ < ‖2a‖²` for some `a` is a square |

**`LocalAniso`: anisotropic at `q'`.**

| theorem | statement |
|---|---|
| `exists_scaled`, `toZMod_eq_zero_iff`, `not_dvd_one_padic` | scale a nonzero vector of `ℚ_p⁴` into `ℤ_p⁴` with a coordinate `1`; reduction mod `p` |
| `descent_nonresidue` | if `s² + c t² = 0` only at `0` in `𝔽_p`, then `y₀² + c y₁² + p(y₂² + c y₃²) = 0` in `ℤ_p` forces `p ∣ yᵢ` for all `i` |
| **`aniso_of_nonresidue`** | so `ℍ[ℚ_p, −c, −p]` is anisotropic; used with `c = 1, 3, 1, 2` at `p = 3, 5, 7, 13` |
| `four_sq_zmod8`, **`aniso_two`** | four squares in `ℤ/8`, one of them `1`, never sum to `0`; so `ℍ[ℚ_2, −1, −1]` is anisotropic |

**`LocalIso`: isotropic away from `q'`.**

| theorem | statement |
|---|---|
| `not_aniso_of_sq`, `not_aniso_of_int_sq` | `z² = a x₁² + b x₂² − ab x₃²` with `z ≠ 0` is a nonzero zero `(z, x₁, x₂, x₃)` of `nrd` |
| `exists_sq_of_odd`, `exists_sq_two` | an integer `r ≡ 1 mod p` (`p` odd), or `r ≡ 1 mod 8` (`p = 2`), is a square in `ℤ_p` |
| **`not_aniso_odd`** | at odd `p ∤ ab`: `a s² + b t² = 1` has a solution over `𝔽_p` (Mathlib's `FiniteField.exists_root_sum_quadratic`), and Hensel lifts `√(a s² + b t²)` |
| `not_aniso_two_one_three`, `_two_one_seven`, `_two_two_thirteen`, `_two_three_five` | at `2`: `√−7 = √(−1·2² − 3)`, `√−7`, `√−15 = √(−2 − 13)`, `√−23 = √(−3 − 5 − 15)` in `ℤ_2` (each `≡ 1 mod 8`) |
| `not_aniso_three_three_five` | at `3` for `(−3, −5)`: `√−5` in `ℤ_3` (`−5 ≡ 1 mod 3`) |

**`RamifiedExactly`: the door and the five.**

| theorem | statement |
|---|---|
| **`isDefiniteRamifiedExactlyAt_of_aniso_iff`** | for integers `a, b < 0` and a prime `q`: if `ℍ[ℚ_P, a, b]` is anisotropic exactly when `P = q`, for every prime `P`, then `IsDefiniteRamifiedExactlyAt a b q` |
| `nonresidue_three`, `_five`, `_seven`, `_thirteen` | `−1`, `−3`, `−1`, `−2` are not squares mod `3`, `5`, `7`, `13` (`decide`) |
| `aniso_iff_eq_two`, `_three`, `_five`, `_seven`, `_thirteen` | `ℍ[ℚ_P, a, b]` is anisotropic exactly at `P = q'` |
| **`isDefiniteRamifiedExactlyAt_two`** | `IsDefiniteRamifiedExactlyAt (−1) (−1) 2` |
| **`isDefiniteRamifiedExactlyAt_three`** | `IsDefiniteRamifiedExactlyAt (−1) (−3) 3` |
| **`isDefiniteRamifiedExactlyAt_five`** | `IsDefiniteRamifiedExactlyAt (−3) (−5) 5` |
| **`isDefiniteRamifiedExactlyAt_seven`** | `IsDefiniteRamifiedExactlyAt (−1) (−7) 7` |
| **`isDefiniteRamifiedExactlyAt_thirteen`** | `IsDefiniteRamifiedExactlyAt (−2) (−13) 13` |

**The doors that take these.** `hdef : IsDefiniteRamifiedExactlyAt a b q'` is a hypothesis of:
- `RH.CdBalance.cd_ss_shtuka`, `cd_ss_shtuka_ramanujan` and `cd_ss_shtuka_ramanujan_maximal` (`CdSSGenus`);
- `cd_frobenius_global_of_cerednikDrinfeld` (`CdGlobal`);
- `cd_shift_jB` and `cd_shift_jA` (`CdGamma`): `(−1, −(4m + 3))` and `(−3, −(3m + 2))`, so `m = 0, 1` and `m = 1` here;
- `OggFrobCD` and `OggRings`.

At `2, 3, 5, 7, 13` these five discharge it.
- **`cd_shift_jB` and `cd_shift_jA` have `hdef` as their only hypothesis.** `CdShift.lean` applies them, so the
  following hold with no hypothesis:
  - `cd_shift_three` (`Lam1 0`), `cd_shift_five` (`Lam0 1`) and `cd_shift_seven` (`Lam1 1`);
  - in each, Čerednik–Drinfeld's adelic `π` (the FLT tree's prime Hecke set `= πU`) shifts the class set as the
    global `j` does.
- The other doors are not instantiated. Their remaining hypotheses are the FLT statements; the `he` bridge is proved in
  the next section.

**Not written.**
- The same three steps give the families `(−1, −p)`, `p ≡ 3 mod 4`, and `(−3, −p)`, `p ≡ 2 mod 3`, which `CMFrobFixed`,
  `CdGamma` and `Order167` (`(−1, −167)` at `167`) take as hypotheses. Done in the last section.
  - At `p`: `aniso_of_nonresidue` with `c = 1` or `3`. For `c = 3` this needs `−3` not a square mod `p`, which is
    quadratic reciprocity.
  - At odd `ℓ ∤ ab`: `not_aniso_odd`.
  - At `2`, and at `3` for `(−3, −p)`: one `r ≡ 1 mod 8` (or `≡ 1 mod 3`) for each residue of `p`.
- **The `he` bridge** (item 3 of the recommended order): done in the next section.

## Done (Tom: "Yes, start it"): the `he` bridge

**What it proves.**
- FLT's level-one matching statement gives the matching `e` together with `he` (`he_of_matching`).
- So `cd_ss_shtuka_ramanujan_maximal` holds with `e`, `he` replaced by that one FLT statement and finiteness of the
  class set (`cd_ss_shtuka_ramanujan_of_matching`).
- The Čerednik–Drinfeld shtuka on the supersingular genus, Ramanujan at every `ℓ ≠ q'`, then rests on:
  - the FLT tree's statements;
  - the quaternion data `hdef`, `γ`, `Λ₁ = span ℤ v`;
  - Deuring's `X₁`, `θ₁`.

Four modules in `Vendor/Whole/Dec15/CdData/`, 16 theorems, standard axioms (`axioms.out`). Every FLT result used is a
theorem of the FLT tree (`p2m_exact_reverting`), not a statement:
- `exists_isDualPair_of_mem_rationalHomSet`, `comp_mem_rationalHomSet`;
- `Affine.Point.exists_zsmul_eq_of_isAlgClosed`, `exists_addEquiv_point_variableChange`;
- `isModuliPlaceOf_nonempty`;
- `Place.evalAt_congr`, `Place.evalAt_algebraMap`;
- `ofFiniteIdele_eq_ofFiniteIdele_iff`, `ofFiniteIdele_diagonal_mul`.

From Mathlib it uses `exists_variableChange_of_j_eq` (equal `j` gives isomorphic curves over a separably closed
field).

**`HeClass`: same target, same class** (the direction of Deuring's correspondence the bridge needs).

| theorem | statement |
|---|---|
| `classSet_mk_eq_of_ofFiniteIdele_eq_smul` | `L_{x'} = g·L_x` with `g ∈ B×` gives `[x'] = [x]` |
| `dual_comp_comp`, `comp_dual_comp`, `intCast_end_apply`, `eq_of_star_mul_eq` | the algebra of dual pairs on points, and solving `v*(d y₀) = c (d' y₁)` |
| **`classSet_eq_of_kernelIdealSet`** | two nonzero isogenies `χ, χ' : X₁ → W` with `θ₁(I(χ)) = (d·L_x)*`, `θ₁(I(χ')) = (d'·L_{x'})*` give `[x'] = [x]` |

Proof of the last row:
- with `σ` dual to `χ`, `(ρχ)(σχ') = n·(ρχ')` for every `ρ : W → X₁`;
- `v = θ₁(σχ')` is a unit, since `(σχ')(σ'χ) = (σ'χ)(σχ') = n n'`;
- so `L_{x'} = (n⁻¹ d'⁻¹ v* d)·L_x`.

**`HeSupersingular`: a curve isogenous to `X₁` is supersingular.**

| theorem | statement |
|---|---|
| `eq_zero_of_pow_smul` | no `p`-torsion gives no `p^k`-torsion |
| **`noTorsion_of_isogeny`** | a nonzero isogeny `X₁ → W` with `X₁` supersingular: `W` has no point of order `q'`. A point `P` of order `q'` has a `q'^N`-th root `Q` (`N = n`, divisibility), `σQ = 0`, so `nQ = 0` and `q'^{N+1} ∣ n = N` |
| **`mem_ssJSet_of_isogeny`** | `W.j ∈ ssJSet q' κ`: every curve with the same `j` is a change of variables of `W` |

**`HePlace`: the level-one moduli place of `W` is a supersingular place.**

| theorem | statement |
|---|---|
| `comapHom`, `mem_maximalIdeal_of_eq_comap`, `mk_ne_zero` | nonunits pull back along a comap of valuation rings |
| `isModuliPlaceOf_moduliPlaceOfPoint_one`, `isModuliPlaceOf_moduliPlace_one` | `moduliPlace κ 1 W C`, `C` trivial, is a moduli place of a point with `j = W.j` |
| **`exists_ssPlace_of_moduliPlace_one`** | for `W.j` supersingular, the restriction `V` of the moduli place to `κ(j)` is in `ssPlaces q' 1 κ` with `V(j) = W.j` |

How the last row's facts come out of FLT's `ModuliTestDatum`:
- `j − W.j` is a nonunit, giving `V(j) = W.j` by `evalAt_congr`;
- the residue field is `κ` through `res`, so `V` is rational;
- `j` and `j(q^1)` map to the curve's `j` in the valuation ring, so `V` is affine.

**`HeBridge`: the bridge and the door.**

| theorem | statement |
|---|---|
| **`he_of_matching`** | a matching `Φ : ClassSet ≃ ssPlaces q' 1 κ` in FLT's form satisfies `he`. For `χ : X₁ → W`: `W` is supersingular, its moduli place `V` is `Φ(x')` for some `x'`, the matching gives `χ' : X₁ → W` in the class `x'`, and same target gives same class, so `Φ(x) = V` |
| **`cd_ss_shtuka_ramanujan_of_matching`** | `cd_ss_shtuka_ramanujan_maximal` with `e`, `he` replaced by `CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring` and `Fintype (ClassSet …)` |

The families `(−1, −p)` and `(−3, −p)` of the previous section are done in the last section.

## Done (Tom: "Yes, build it"): the instance at `2, 3, 5, 7, 13`

`Vendor/Whole/Dec15/CdData/CdInstances.lean`, 6 theorems, standard axioms.

| theorem | statement |
|---|---|
| **`cd_ss_shtuka_ramanujan_of_deuring`** | `cd_ss_shtuka_ramanujan_of_matching` with `X₁`, `hss`, `θ₁` taken from the FLT statement `WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder` |
| **`cd_ss_shtuka_ramanujan_two`** | `(−1, −1)`, the Hurwitz order, `vHurwitz`: `∃ γ, nrd γ = 2 ∧` the Čerednik–Drinfeld shtuka on the supersingular genus exists and is Ramanujan at every `ℓ ≠ 2` |
| **`cd_ss_shtuka_ramanujan_three`** | the same for `Lam1 0` in `(−1, −3)` at `3` |
| **`cd_ss_shtuka_ramanujan_five`** | the same for `Lam0 1` in `(−3, −5)` at `5` |
| **`cd_ss_shtuka_ramanujan_seven`** | the same for `Lam1 1` in `(−1, −7)` at `7` |
| **`cd_ss_shtuka_ramanujan_thirteen`** | the same for `O13` in `(−2, −13)` at `13` |

**Discharged by the record's theorems:**
- `hdef`: `isDefiniteRamifiedExactlyAt_*`;
- the maximal order and `γ`: `gamma_*`;
- the generators: `hurwitzOrder_eq_span`, `span_vLam1`, `span_vLam0`, `span_v13`;
- the matching `e`, `he`: `he_of_matching`;
- at `2` and `3`, finiteness of the class set: it has one element (`classNumberOne_two`, `classNumberOne_three`).

**Still hypotheses:**
- the FLT tree's statements:
  - the twenty of `cd_ss_shtuka_ramanujan_maximal`;
  - the level-one matching;
  - Deuring's curve;
- a valuation ring `A` of `ℚ̄` over `q'`, with its residue-field instances (closed, characteristic `q'`, algebraic over
  `𝔽_{q'}`; in the record these come from `hAlgCl`, `charP_residueField_of_liesOverPrime_def` and the FLT input
  `ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat`);
- `Fintype (ssPlaces …)` (the FLT input `ModularCurve_ssPlaces_finite`);
- the modular-polynomial data with Kronecker's congruence, integral legs and positive widths (the FLT statements
  `hKrC`, `hα`, `hβ`, `hWpos` give them for every `data`);
- at `5`, `7`, `13`: `Fintype (ClassSet …)` was a hypothesis here. It is now proved (next section) and removed.

## Done (Tom: "Yes, prove it"): the class set of a definite order is finite

`Vendor/Whole/Dec15/CdData/ClassFinite.lean`, 15 theorems, standard axioms.

**What it proves.**
- **`finite_classSet`**: for `ℍ[ℚ, a, b]` with `a, b < 0` and an order `Λ = span ℤ v₀`, the FLT tree's
  `ClassSet (finiteIdeleStabilizer Λ)` is finite. This holds for every definite order, not only at the five primes.
- So `cd_ss_shtuka_ramanujan_five`, `_seven` and `_thirteen` no longer take `Fintype (ClassSet …)`.
- Neither the record nor the FLT tree had this before: every use took the finiteness as an instance hypothesis.

**The argument (Minkowski).**

| theorem | statement |
|---|---|
| `realEmb_injective`, `realLattice`, `realLattice_span`, `realEmb_smul` | a `ℤ`-submodule of `B` as a submodule of `ℝ⁴` through `realEmb`, where `nrd` is the Euclidean norm |
| `discreteTopology_realLattice`, `isZLattice_realLattice` | a class lattice `L`, with `N L ⊆ Λ` and `M Λ ⊆ L` (the FLT tree's box lemmas), is a discrete spanning lattice of `ℝ⁴` |
| **`exists_short_mem`** | Minkowski's convex body theorem on the cube `[−r, r]⁴`, `r = covol(L)^{1/4}` (volume `2⁴ covol`): `L` has `γ ≠ 0` with `nrd γ ≤ 4√covol(L)` |
| **`exists_mul_mem_span`** | `γΛ ⊆ L` has index `nrd(γ)²·covol(Λ)/covol(L) ≤ 16·covol(Λ)`, so `K·L ⊆ γΛ` for `K = ⌊16·covol(Λ)⌋!` (`classBound`, depending on `Λ` only) |
| **`exists_overlattice`** | every class has a lattice `g·L_x = L_{gx}` with `Λ ⊆ g·L_x` and `K·g·L_x ⊆ Λ` (`g = γ⁻¹`) |
| **`finite_overlattices`** | lattices between `Λ` and `K⁻¹Λ` are finitely many: each is determined by which of the `K⁴` points `Σ (cᵢ/K)v₀ᵢ` it contains |
| **`finite_classSet`** | a class goes to its bounded overlattice. This is injective because lattices differing by a global unit have the same class (`classSet_mk_eq_of_ofFiniteIdele_eq_smul`) |

**Wired** in the next section: the other doors that took `Fintype (ClassSet …)`.

## Done (Tom: "Wire it in"): the doors without the finiteness hypothesis

**Generator-free finiteness** (`ClassFinite.lean`):
- `exists_generators_of_isOrder`: an order is a free `ℤ`-module (finite and torsion-free) whose `ℤ`-basis is a `ℚ`-basis,
  so it has four generators.
- `finite_classSet_of_isOrder`: so every order of a definite algebra has a finite class set, with no generators given.
- `fintypeClassSet`: that class set as a `Fintype`.

**The doors** (`Vendor/Whole/Dec15/CdData/ClassFiniteDoors.lean`, 7 theorems, standard axioms). Each is the door named
with the `Fintype (ClassSet …)` instance removed:

| theorem | door | why the class set is finite |
|---|---|---|
| `heckeAt_brandtGenus_of_definite`, `mass_brandtGenus_of_definite` | `RH.GluedGenus.heckeAt_brandtGenus`, `mass_brandtGenus` | any order `R` of a definite algebra |
| `frob_eq_heckeAt_brandtGenus_of_definite` | `RH.GluedGenus.frob_eq_heckeAt_brandtGenus` (Frobenius is the gluing at `q'`) | the Eichler order `R = Λ₁ ⊓ Λ₁^m` is an order (`IsOrder.inf`), and `hdef` makes the algebra definite |
| `hecke_eq_heckeAt_brandtGenus_of_definite`, `_of_geom_of_definite` | `RH.GluedGenus.hecke_eq_heckeAt_brandtGenus` and `_of_geom` (the gluing at `ℓ`) | the same |
| `cd_ss_shtuka_ramanujan_of_matching_definite`, `_of_deuring_definite` | `cd_ss_shtuka_ramanujan_of_matching`, `_of_deuring` | `Λ₁` maximal, `hdef` |

Where a conclusion mentions the genus (`brandtGenus R`), it is stated with the instance `fintypeClassSet`.

The `Vendor/Dec12` and `Vendor/Nov…` copies of these doors, and the level-involution and `Bridge167` theorems, are wired in
the last section.

## Done (Tom: "Families first"): `(−1, −p)` and `(−3, −p)`

`Families.lean` (6 theorems) and `FamilyDoors.lean` (8 theorems, 1 def), standard axioms.

**The families.**

| theorem | statement |
|---|---|
| `sq_add_sq_eq_zero_of_mod_four` | `−1` is not a square mod `p ≡ 3 (mod 4)` (Mathlib's `ZMod.exists_sq_eq_neg_one_iff`) |
| `sq_add_three_sq_eq_zero_of_mod_three` | `−3` is not a square mod an odd `p ≡ 2 (mod 3)`: `x² = −3` makes `ω = (x − 1)/2` satisfy `ω² + ω + 1 = 0`, so `ω` has order `3` in `𝔽_p×` and `3 ∣ p − 1` |
| `aniso_iff_neg_one_family`, `aniso_iff_neg_three_family` | anisotropic over `ℚ_P` exactly at `P = p` |
| **`isDefiniteRamifiedExactlyAt_neg_one_family`** | `IsDefiniteRamifiedExactlyAt (−1) (−p) p` for every prime `p ≡ 3 (mod 4)` |
| **`isDefiniteRamifiedExactlyAt_neg_three_family`** | `IsDefiniteRamifiedExactlyAt (−3) (−p) p` for every odd prime `p ≡ 2 (mod 3)` |

How each place is handled:
- **At `p`:** `aniso_of_nonresidue` with the non-residue.
- **At odd `ℓ ∤ 3p`:** `not_aniso_odd`.
- **At `2`:** one solution `≡ 1 (mod 8)` for each residue of `p` mod `8`.
  - `(−1, −p)`: `(2, 1, 0)` for `p ≡ 3`, and `(0, 1, 0)` for `p ≡ 7`.
  - `(−3, −p)`: `(1, 2, 0)`, `(2, 1, 0)`, `(0, 0, 1)`, `(0, 1, 0)` for `p ≡ 1, 3, 5, 7`.
- **At `3` for `(−3, −p)`:** `−p ≡ 1 (mod 3)`.

**The doors** (`hdef` discharged; each needs only `p = 4k + 3` or `p = 3k + 2` prime):

| theorem | door |
|---|---|
| `cd_shift_jB_of_prime`, `cd_shift_jA_of_prime` | `cd_shift_jB`, `cd_shift_jA`: Čerednik–Drinfeld's adelic `π` is the global `j` on `Lam1 m`, `Lam0 m` at every such prime |
| `classSetHeckeMatrix_primeHeckeSet_one_one_Lam0_of_prime`, `_Lam1_of_prime` | `RH.Thesis.Ricci.CMFrob.classSetHeckeMatrix_primeHeckeSet_one_one_Lam0`, `_Lam1`: the level Hecke matrix fixes the class of `1` |
| `frobOnPlacesGeomLevel_fixed_Lam0_of_prime`, `_Lam1_of_prime` | `RH.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam0`, `_Lam1`: Frobenius fixes the place of the class of `1` |
| `isDefiniteRamifiedExactlyAt_167`, `_167_neg_three` | `(−1, −167)` and `(−3, −167)` at `167`: the input `Order167` and `Bridge167` name |
| `bridge167OfNegOne` (def) | a `Bridge167` on an Eichler order of level one of `ℍ[ℚ, −1, −167]`, with its `hdef` field filled. Only the labelling `e` by `Fin 15` and `hT2` (the `2`-Hecke matrix is `brandt167`) remain |

The `Vendor/Nov01/CMFrobFixed` copies of the CM-Frobenius theorems are wired in the last section.

## Done (Tom: "Yes, wire them"): the older copies

`Vendor/Whole/Dec15/CdData/OlderDoors.lean`, 16 theorems, standard axioms. Each is the older door named with the
hypothesis removed. Where the class set's matrices appear in the statement, it is stated with `fintypeClassSet`, and the
hypotheses that mention them follow the `letI`.

| theorem | door | what discharges it |
|---|---|---|
| `levelHecke_sq_of_definite`, `levelHecke_mulVec_one_of_definite`, `_sq_complex_…`, `_mulVec_one_complex_…` | `RH.Thesis.Ricci.LevelInv.levelHecke_*_vendored` (the level Hecke matrix is an involution) | finiteness: `hdef` and the Eichler order `S` |
| `level_eq_frob167_of_definite` | `Bridge167.level_eq_frob167_vendored` | finiteness: the bridge's own `hdef`, `hS` |
| `brandt_ramanujan_of_flt_of_definite` | `RHIntake.BrandtRamanujan.brandt_ramanujan_of_flt_vendored` (Brandt–Ramanujan from the FLT tree) | finiteness: `hdef`, `Λ` maximal |
| `frob_eq_heckeAt_brandtGenus_vendored_of_definite`, `hecke_eq_heckeAt_brandtGenus_vendored_of_definite`, `hecke_eq_heckeAt_brandtGenus_of_geom_vendored_of_definite` | the `Vendor/Dec12` (`ShtukaJoin`, `HeckeJoin`) gluings | finiteness: `hdef`, `R = Λ₁ ⊓ Λ₁^m` |
| `heckeAt_brandtGenus_vendored_of_definite`, `mass_brandtGenus_vendored_of_definite` | the `Vendor/Dec12/BrandtGenus` genus | finiteness: any order of a definite algebra |
| `heckeIncidence_forget_eichler_of_definite` | `RH.FLTLaws.heckeIncidence_forget_eichler_vendored` (the Hecke law for forgetting the level) | finiteness: `Λ'` an order (its pieces are hypotheses there), with `a, b < 0` added |
| `classSetHeckeMatrix_primeHeckeSet_one_one_Lam0_vendored_of_prime`, `_Lam1_…`, `frobOnPlacesGeomLevel_fixed_Lam0_vendored_of_prime`, `_Lam1_…` | the `CMFrobFixed` CM fixed points | `hdef`: the family theorems |

**Not wired:** `RH.FLTLaws.heckeIncidence_forget_vendored`. It is over arbitrary subgroups `U' ≤ U`, with no order, so
`finite_classSet` does not apply to it.

`gen_older.py` (from a session scratchpad, 2026-12-17) generated `Vendor/Whole/Dec15/CdData/OlderDoors.lean`.
