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
| **`hdef : IsDefiniteRamifiedExactlyAt a b q'`** | `a < 0`, `b < 0`, and at every finite place `v`, `ℍ ⊗ ℚ_v` is a division algebra exactly when `v = q'` | **quaternion, local** | **no instance is proved in the record or the FLT tree**, which only uses it as a hypothesis. None was found in OpenAI's statement list (their files are general over number fields, and their proofs were not read). See below |
| `X₁`, `hss`, `θ₁`, `hθ₁`, `hθ₁Λ` | a supersingular curve whose endomorphism ring is `Λ₁` (Deuring) | FLT statement | `RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder`, imported as a `Prop`; its input is `hdef` |
| `e`, `he` | the matching `ClassSet ≃ ssPlaces`, with the moduli-place condition the Čerednik–Drinfeld theorem needs | FLT statement plus a **bridge** | the FLT input `CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring` gives `e` at level one, but in **kernel-ideal / `j`-invariant form**, not the moduli-place form `he`. A bridge is needed, through the FLT tree's `IsModuliPlaceOf` theorems (`eq_of_isModuliPlaceOf`, `isModuliPlaceOf_nonempty`, `IsModuliPlaceOf_mem_toValuationSubring_of_isIntegral_jModElt`). It also needs `Fintype (ClassSet …)`, which at class number one follows from `classNumberOne_two`/`_three` (open at `5, 7, 13`) |
| `data`, `hKr` | the modular polynomial `Φ_{q'}` and Kronecker's congruence | FLT theorems and statements | existence in the tree: `ModularCurve.PhiGen_exists_modularPolynomialData_coeff_eq`, `exists_modularPolynomialData_evalSymm` (`Vendor/FLT/Theorems`). Kronecker: `ModularCurve_kroneckerCongruence`, an FLT statement covering every `data` |
| `hlegs`, `hw` | integrality of the two degeneracy maps; positive widths | FLT statements | `ModularCurve_heckeAlphaCIntegral_unconditional`, `…BetaC…`, `ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces` |
| the 19 inputs of `ramanujan_ssGenus` | the FLT tree's statements behind `ramanujan_every_level` | FLT statements | imported, as everywhere in the record |
| `A`, `hA`, and the residue-field instances | a valuation ring of `ℚ̄` over `q'`; `κ` algebraically closed of characteristic `q'` | standard plus an FLT statement | `ValuationSubring_isAlgClosed_residueField_of_isAlgClosed` (FLT statement) |

So, apart from the FLT tree's statements (which the record treats as proved in the FLT tree and imports as `Prop`s):
- **`IsDefiniteRamifiedExactlyAt`** is the only quaternion-side fact nothing proves.
- **The `he` bridge** is the only missing join between FLT statements.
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

**What remains for `hdef` at the five algebras: the local computations.**
- At `v = q'`: show `nrd` is anisotropic over `ℚ_{q'}`.
- At every other `v`: show it is isotropic.
- Mathlib's `Rat.HeightOneSpectrum.adicCompletion.padicEquiv` identifies `v.adicCompletion ℚ` with `ℚ_p`, so this can be
  done in `ℚ_p` with `PadicInt` and Mathlib's Hensel lemma.
- The splitting at `v ∤ 2abq'` is one uniform argument: solve mod `v`, then lift.
- The places `v | 2ab`, `v ≠ q'` are `2` (and `3` for `(−3, −5)`).

**The `he` bridge** (item 3 of the recommended order) is not started.
