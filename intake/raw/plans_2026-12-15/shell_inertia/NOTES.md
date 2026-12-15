# shell_inertia: the inertia at 2, 3, 5, 7 fills its shell (2026-12-15)

Tom: "put it all in the tree". The brief: prove the hypothesis `RH.ShellDoor.ShellInertia p` for `p = 2, 3, 5, 7` on the
standard axioms, and feed `RH.ShellDoor.twist_eq_of_shells` with it.

**The Lean.** In the tree at `Vendor/Whole/Dec15/ShellInertia/ShellInertia.lean`: module
`Vendor.Whole.Dec15.ShellInertia.ShellInertia`, namespace `RH.ShellInertia`, 23 theorems and one local `def` (the discrete
topology on `Zbar`). It imports `RH.ShellDoor` and three Mathlib modules (`RingTheory.Invariant.Profinite`,
`FieldTheory.Galois.Profinite`, `NumberTheory.NumberField.Cyclotomic.Basic`). Pin: rh-lean's (Lean v4.33.1, Mathlib
`0df444a`). Built with `lake build Vendor.Whole.Dec15.ShellInertia.ShellInertia`. `Axioms.lean` here prints the axioms of
all 23 theorems into `axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`. No `sorry`, `axiom` or
`native_decide`; `scripts/forbidden-scan.sh` is clean. Not imported by `Vendor.lean` (shared file; the parent session
decides).

## Sources

- The statement: `Vendor/Whole/Dec14/ShellDoor/ShellDoor.lean:181` (`ShellInertia`), with `OnShell` (:57), `cyc` (:144),
  `cyc_spec` (:148), `IsInertiaAt` (:170). The other direction, `cyc_onShell_of_inertia` (:259), is used as proved there.
- The doors fed: `twist_eq_of_shells` (:313), `unramified_twist_iff` (:301), `tear_ramified_at_three` (:333).
- `Zbar`, `restrictToZbar`: `Definitions/Def_U64_GluedGenus.lean:235, 256`; `algebraMap_restrictToZbar_vendored`:
  `Vendor/Dec12/GluedGenus.lean:68`.
- Mathlib (pinned), used as theorems:
  - `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`, `Ideal.Quotient.stabilizerHom_surjective_of_profinite`:
    `Mathlib/RingTheory/Invariant/Profinite.lean:61, 175` (Andrew Yang);
  - `IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow`:
    `Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean:81` (the integers of `ℚ(ζ_{p^k})` are `ℤ[ζ]`);
  - `InfiniteGalois.fixedField_fixingSubgroup`: `Mathlib/FieldTheory/Galois/Infinite.lean:85`;
  - compactness of `Gal(K/k)` for `K/k` Galois: `Mathlib/FieldTheory/Galois/Profinite.lean:329`;
  - `stabilizer_isOpen_of_isIntegral`: `Mathlib/FieldTheory/KrullTopology.lean:260`;
  - `Normal.minpoly_eq_iff_mem_orbit`: `Mathlib/FieldTheory/Normal/Basic.lean:238`;
  - `Polynomial.cyclotomic_eq_minpoly_rat`: `Mathlib/RingTheory/Polynomial/Cyclotomic/Roots.lean:178`.

## The theorems

| Theorem | Statement |
|---|---|
| `shellInertia_two`, `_three`, `_five`, `_seven` | `RH.ShellDoor.ShellInertia p`: every unit `u ≡ 1 (mod m_p)` of `ℤ/5040` is `cyc σ` for some `σ` inertia at `p` |
| `shellInertia_of_mem` | the same for any `p ∈ {2, 3, 5, 7}` |
| `twist_eq_of_shells` | `RH.ShellDoor.twist_eq_of_shells` with the four `ShellInertia` hypotheses removed: if `ρ` and `ρ ⊗ χ` (χ mod 5040) are unramified at 2, 3, 5, 7 then `χ = 1` and `ρ ⊗ χ = ρ` |
| `unramified_twist_iff` | for `ρ` unramified at `p ∈ {2, 3, 5, 7}`: `ρ ⊗ χ` unramified at `p` iff `χ` trivial on the `p`-shell, no hypothesis |
| `tear_ramified_at_three` | `ρ` unramified at 3 implies `ρ ⊗ χ₋₃` is not, no hypothesis |
| `exists_inertia_of_prime_pow` | the general step: for any prime `p`, `k`, primitive `p^k`-th root of unity `η` in `Zbar`, prime `Q` of `Zbar` containing `p`, and `σ₀ ∈ Gal(ℚ̄/ℚ)`, some `σ` has `σ η = σ₀ η` and `σ x − x ∈ Q` for all `x ∈ Zbar` |
| `shellInertia_of` | `ShellInertia p` from `5040 = m·p^k`, the shell algebra at `p` and `cyc_onShell_of_inertia` |
| `exists_intCast_add` | an algebraic integer fixed by `Gal(ℚ̄/ℚ(η))` is `n + (η − 1)y` with `n ∈ ℤ`, `y ∈ Zbar` |
| `sub_one_mem_of_pow_eq_one` | `η^{p^k} = 1` gives `η − 1 ∈ Q` for every prime `Q ∋ p` |
| `intCast_mem_iff` | an integer `n` lies in a prime `Q ∋ p` iff `p ∣ n` |
| `mem_iff_of_fixed` | two primes containing `p` contain the same elements of the fixed ring of `Gal(ℚ̄/ℚ(η))` (one prime of `ℤ[η]` over `p`) |
| `units_eq_of_shell` | two units on the `p`-shell that agree on `ζ₅₀₄₀^{m_p}` are equal |
| `exists_prime_over` | a prime of `Zbar` over `p` exists |
| `restrictToZbar_eq`, `smul_coe`, `pow_eq_one_of_coe` | `restrictToZbar σ x` is Mathlib's action `σ • x` on the integral closure; coercions |
| `continuousSMul_zbar`, `zbar_discrete`, `isAlgClosure_rat`, `isGalois_rat` | the setting, as local instances: Krull topology on `Gal(ℚ̄/ℚ)`, discrete `Zbar`, continuous action, `ℚ̄/ℚ` Galois |

## How it is proved

Write `5040 = m·p^k` and `η = ζ₅₀₄₀^m`, a primitive `p^k`-th root of unity, `H = Gal(ℚ̄/ℚ(η))`, `A` the ring of
`H`-invariants in `Zbar`.

1. `A = ℤ + (η − 1)·Zbar ∩ A`: the fixed field of `H` is `ℚ(η)`, its integers are `ℤ[η]`, and `f(η) − f(1)` is a multiple of
   `η − 1`.
2. `η − 1` lies in every prime over `p` (characteristic `p`). So an element `n + (η − 1)y` of `A` lies in a prime over `p`
   exactly when `p ∣ n`: `A` has one prime over `p` and its residues are those of `ℤ`. This is the total ramification of
   `p` in `ℚ(ζ_{p^k})`, in the form the proof needs.
3. Given `u` on the `p`-shell, `σ₀ ζ = ζ^u` exists because `ζ^u` and `ζ` have the same minimal polynomial `Φ₅₀₄₀`.
4. Fix a prime `Q` of `Zbar` over `p`. By (2), `σ₀Q` and `Q` meet `A` in the same prime, so `H` (compact, acting
   continuously on the discrete `Zbar`) carries `σ₀Q` to `Q`: `σ₁ = hσ₀` stabilizes `Q` and still sends `η` to `σ₀η`.
5. By (2), `σ₁⁻¹` acts on `Zbar/Q` fixing the residues of `A`. The stabilizer of `Q` in `H` maps onto those automorphisms,
   so some `g` in it acts as `σ₁⁻¹` there; `σ = gσ₁` is the identity on `Zbar/Q` (inertia at `p`) and sends `η` to `σ₀η`.
6. `σ` inertia at `p` gives `cyc σ` on the `p`-shell (`cyc_onShell_of_inertia`); `σ η = η^u` gives `cyc σ ≡ u (mod p^k)`;
   the shell gives `cyc σ ≡ u (mod m)`. So `cyc σ = u`, by `N·m = 0` and the idempotent `e_p` of `RH.ShellDoor`
   (`945 = 315·3`, `1 − 945 = 16·(−59)`; `2800 = 560·5`, `1 − 2800 = 9·(−311)`; `2016 = 1008·2`, `1 − 2016 = 5·(−403)`;
   `4320 = 720·6`, `1 − 4320 = 7·(−617)`, each checked by `decide` in `ZMod 5040`).

## What is proved, cited, or only an identification

- Proved in Lean: everything in the table, from Mathlib's theorems listed above. Nothing is cited without proof and no
  hypothesis remains: `ShellInertia 2, 3, 5, 7` were the only hypotheses of `twist_eq_of_shells` beyond the
  unramifiedness of `ρ` and `ρ ⊗ χ`, and those stay (they are the content of the door).
- `IsInertiaAt` is the file's definition (some prime `Q` over `p` with `σ ≡ id mod Q` on all of `Zbar`), which is
  membership in the union of the inertia groups at `p`. The proof gives exactly that; no other notion of inertia is used.
- The general step `exists_inertia_of_prime_pow` holds for every prime `p` and every `k`: inertia at any prime over `p`
  maps onto `Gal(ℚ(ζ_{p^k})/ℚ)`. Only the assembly with `ZMod 5040` is specific to the four shells.
- One technical point: instance search finds `DivisionRing.toRatAlgebra` on `ℚ̄`, while Mathlib's `IsAlgClosure` instance is
  stated for `AlgebraicClosure.instAlgebra`. `isAlgClosure_rat` bridges them (as `RH.GluedGenus` already does for
  `IsAlgebraic`); it and the topology on `Zbar` are local instances, so importing the module changes no elaboration
  elsewhere.

## Where it feeds

- `RH.ShellInertia.twist_eq_of_shells` is `RH.ShellDoor.twist_eq_of_shells` without its inertia hypotheses.
- `Vendor/Whole/Dec15/FamilyNodes/TwistStitch.lean` (`conj_of_agree5040_shells`, `deligneDeltaShells_iff_mend`) takes
  `ShellInertia 2, 3, 5, 7` as hypotheses; `shellInertia_two`, `_three`, `_five`, `_seven` discharge them. That file was
  not edited.
- What stays open in `RH.ShellDoor`'s notes is unchanged: existence of an extension of grh-compact's representation that
  is unramified at 2, 3, 5, 7. The door is uniqueness.
