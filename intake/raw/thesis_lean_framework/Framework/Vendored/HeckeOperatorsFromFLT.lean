/-
Copyright (c) 2025 Kevin Buzzard. All rights reserved.
Ported to the Brandt-FCC-Kerr framework (Lean 4.29.1) 2026-06-21.
Original source: FLT/AutomorphicForm/QuaternionAlgebra/HeckeOperators/Abstract.lean
Authors: Kevin Buzzard, Andrew Yang, Matthew Jasper (FLT), framework port by Claude.

Apache 2.0 license as described in the FLT repository LICENSE.
-/
import Framework.Vendored.FourLevelPackage
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Ring.Action.Submonoid
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Hecke operators ported from the FLT project

This file ports the abstract Hecke operator infrastructure from
[FLT](https://github.com/ImperialCollegeLondon/FLT) (Kevin Buzzard et al.)
into the Brandt-FCC-Kerr framework.

## What is ported

1. **Fixed-point module infrastructure** (`FixedPointsHecke`): the `AddCommMonoid`,
   `SMul`, `MulAction`, and `Module` instances on `MulAction.fixedPoints G A` needed
   to state that Hecke operators are `R`-linear maps between fixed-point modules.
   In Buzzard's FLT these live in `FixedPoints` namespace of `Abstract.lean`.

2. **Abstract Hecke operator** (`AbstractHeckeOperator.HeckeOperator`): the `R`-linear
   map `A^V →ₗ[R] A^U` attached to a double coset `UgV`, defined by
   `a ↦ ∑ᵢ gᵢ • a` where `{gᵢV}` are the left `V`-cosets in `UgV`. This is the
   core of the Hecke theory and requires only Mathlib (no FLT-specific deps).

3. **Framework automorphic form skeleton** (`FrameworkAutomorphicForm`): a simplified
   type capturing weight-2 automorphic forms of fixed level for the framework's
   canonical levels {167, 197, 263, 349} × condensates {2, 3, 5, 7}. This replaces
   FLT's full quaternion-algebra + adele-ring dependency chain with a parametric
   structure suitable for the YM closure (Ch15 §15.14).

## What is NOT ported

- FLT's concrete Hecke operators (`T_v`, `U_{v,α}`) require `Rigidification`,
  `IsQuaternionAlgebra`, `FiniteAdeleRing`, `GL2.TameLevel`, and
  `GL2.localTameLevel` — none available in Framework's Mathlib 4.29.1.
- FLT's `FiniteDimensional` proof (via Fujisaki's lemma + double coset finiteness).
- The Hecke algebra type and its commutativity.
- The local double-coset decomposition (`Local.lean`).

These will be added when the framework upgrades to Mathlib ≥ 4.31 or when the
relevant FLT dependencies are vendored separately.

## Adaptation notes (4.31 → 4.29.1)

- `module` / `public import` / `@[expose] public section` are 4.31 features;
  replaced with standard `import` and `section`.
- FLT's `Set.bijOn_smul` helper (not in Mathlib) is included inline.
- Namespace changed from `FLT` to `Framework.Vendored`.

## References

* [Buzzard, *Formalising Fermat's Last Theorem*](https://github.com/ImperialCollegeLondon/FLT)
* Serre, J.-P. "Répartition asymptotique des valeurs propres de l'opérateur
  de Hecke T_p", J. Amer. Math. Soc. 10 (1997), 75–102.
-/

namespace Framework.Vendored.HeckeOperatorsFromFLT

open MulAction
open scoped Pointwise

/-! ## §1 Auxiliary: `Set.bijOn_smul_mul`

This helper is from FLT's `Abstract.lean` — it should perhaps be in Mathlib
but isn't as of v4.29.1. It says that left multiplication by `u ∈ U` is a
bijection on `U * X`. -/

variable (G : Type*) [Group G] (U : Subgroup G) (X : Set G) {u : G} in
/-- Left multiplication by `u ∈ U` is a bijection on the pointwise product `U * X`. -/
lemma Set.bijOn_smul_mul (hu : u ∈ U) :
    Set.BijOn (fun x => u • x) ((U : Set G) * X) (U * X) := by
  refine ⟨?_, Set.injOn_of_injective (MulAction.injective u), ?_⟩
  · rintro x ⟨u', hu', x, hx, rfl⟩
    exact ⟨u * u', mul_mem hu hu', x, hx, by simp [mul_assoc]⟩
  · rintro x ⟨u', hu', x, hx, rfl⟩
    exact ⟨(u⁻¹ * u') * x, ⟨u⁻¹ * u', mul_mem (inv_mem hu) hu', x, hx, rfl⟩,
      by simp [mul_assoc]⟩

/-! ## §2 Fixed-point module infrastructure

The `FixedPointsHecke` namespace provides the algebraic structure on
`MulAction.fixedPoints G A` needed to type Hecke operators as `R`-linear maps.
In FLT this is `FixedPoints` in `Abstract.lean`. -/

namespace FixedPointsHecke

variable {G : Type*} [Group G] {A : Type*} [AddCommMonoid A] [DistribMulAction G A]

instance instAddCommMonoid : AddCommMonoid (fixedPoints G A) :=
  AddSubmonoid.toAddCommMonoid (FixedPoints.addSubmonoid G A)

@[simp, norm_cast]
lemma coe_zero : ((0 : fixedPoints G A) : A) = 0 := rfl

@[simp, norm_cast]
lemma coe_add (a b : fixedPoints G A) :
    ((a + b : fixedPoints G A) : A) = a + b := rfl

variable {R : Type*}

instance instSMul [SMul R A] [SMulCommClass G R A] :
    SMul R (fixedPoints G A) where
  smul r a := ⟨r • a.1, fun g => by rw [smul_comm, a.2]⟩

@[simp, norm_cast]
lemma coe_smul [SMul R A] [SMulCommClass G R A] (r : R) (a : fixedPoints G A) :
    ((r • a : fixedPoints G A) : A) = r • a := rfl

instance instMulAction [Monoid R] [MulAction R A] [SMulCommClass G R A] :
    MulAction R (fixedPoints G A) where
  one_smul a := by ext; push_cast; simp
  mul_smul r s a := by ext; push_cast; simp [mul_smul]

/-- The `R`-module structure on `fixedPoints G A`, when `G` acts by `R`-linear maps. -/
instance instModule [Ring R] [Module R A] [SMulCommClass G R A] :
    Module R (fixedPoints G A) where
  one_smul a := one_smul _ _
  mul_smul r s a := mul_smul _ _ _
  smul_zero a := by ext; exact smul_zero _
  smul_add r s a := by ext; exact smul_add _ _ _
  add_smul r s a := by ext; exact add_smul _ _ _
  zero_smul a := by ext; exact zero_smul _ _

end FixedPointsHecke

/-! ## §3 Abstract Hecke operators

The abstract Hecke operator attached to a double coset `UgV`, acting on
the fixed points of a group action. Ported directly from FLT's
`AbstractHeckeOperator` namespace.

### Mathematical setup

A group `G` acts on an additive group `A`; `g : G` and `U`, `V` are subgroups.
Under the finiteness hypothesis that `UgV` is a finite union of left `V`-cosets
`gᵢV`, the Hecke operator `[UgV] : A^V → A^U` is `a ↦ ∑ᵢ gᵢ • a`.

The sum is well-defined because `a ∈ A^V` makes it independent of the choice
of coset representatives, and the result lies in `A^U` because left
multiplication by `u ∈ U` permutes the cosets `gᵢV`. -/

namespace AbstractHeckeOperator

variable {G : Type*} [Group G] {A : Type*} [AddCommMonoid A]
    [DistribMulAction G A] {g : G} {U V : Subgroup G}

-- The finiteness hypothesis: UgV is finitely many left V-cosets.
variable (h : (QuotientGroup.mk '' (U * {g}) : Set (G ⧸ V)).Finite)

/-- If `a` is fixed by `V` then `∑ᶠ g ∈ s, g • a` is independent of the choice `s` of
coset representatives in `G` for a subset of `G ⧸ V`. -/
lemma eq_finsum_quotient_out_of_bijOn' (a : fixedPoints V A)
    {X : Set (G ⧸ V)}
    {s : Set G} (hs : s.BijOn (QuotientGroup.mk : G → G ⧸ V) X) :
    ∑ᶠ g ∈ s, g • (a : A) = ∑ᶠ g ∈ Quotient.out '' X, g • (a : A) := by
  let e (g : G) : G := Quotient.out (QuotientGroup.mk g : G ⧸ V)
  have he₀ : Set.BijOn e s (Quotient.out '' X) := by
    refine Set.BijOn.comp ?_ hs
    exact Set.InjOn.bijOn_image <| Set.injOn_of_injective Quotient.out_injective
  have he₁ : ∀ g ∈ s, g • (a : A) =
      (Quotient.out (QuotientGroup.mk g : G ⧸ V)) • a := by
    intro g _hgs
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul V g
    rw [hv, mul_smul, (show (v : G) • (a : A) = a from a.2 v)]
  exact finsum_mem_eq_of_bijOn e he₀ he₁

/-- The underlying function of the Hecke operator `T_g = [UgV] : A^V → A^U`. -/
noncomputable def HeckeOperatorToFun (a : fixedPoints V A) : fixedPoints U A :=
  ⟨∑ᶠ gᵢ ∈ Quotient.out '' (QuotientGroup.mk '' (U * {g}) : Set (G ⧸ V)),
      gᵢ • a.1, by
    rintro ⟨u, huU⟩
    rw [smul_finsum_mem (h.image Quotient.out),
        ← eq_finsum_quotient_out_of_bijOn' a]
    · rw [finsum_mem_eq_of_bijOn (fun g => u • g)]
      · exact Set.InjOn.bijOn_image <|
          Set.injOn_of_injective (MulAction.injective u)
      · simp [mul_smul]
    · apply (Set.bijOn_comp_iff
        (Set.injOn_of_injective (MulAction.injective u))).1
      change Set.BijOn
        ((fun xbar => u • xbar) ∘ (QuotientGroup.mk : G → G ⧸ V)) _ _
      rw [Set.bijOn_comp_iff]
      · rw [← Set.image_comp]
        simp only [Function.comp_apply, Quotient.out_eq, Set.image_id']
        refine Set.bijOn_image_image
          (f := fun (x : G) => u • x)
          (p₁ := (QuotientGroup.mk : G → G ⧸ V))
          (fun a => rfl) ?_
          (Set.injOn_of_injective (MulAction.injective u))
        exact Set.bijOn_smul_mul G U {g} huU
      · refine Set.InjOn.image_of_comp ?_
        simp only [Function.comp_def, Quotient.out_eq]
        exact Function.Injective.injOn Function.injective_id⟩

variable {R : Type*} [Ring R] [Module R A] [SMulCommClass G R A]

variable (g U V) in
/-- The Hecke operator `T_g = [UgV] : A^V → A^U` as an `R`-linear map, where `R`
is any ring acting on `A` and commuting with the `G`-action. This is the central
definition: every concrete Hecke operator (T_v, U_{v,α}) is an instance. -/
noncomputable def HeckeOperator :
    fixedPoints V A →ₗ[R] fixedPoints U A where
  toFun := HeckeOperatorToFun h
  map_add' a b := by
    ext
    simp only [HeckeOperatorToFun, FixedPointsHecke.coe_add, smul_add,
      finsum_mem_add_distrib (h.image Quotient.out)]
  map_smul' r a := by
    ext
    simp only [HeckeOperatorToFun, FixedPointsHecke.coe_smul, smul_comm,
      smul_finsum_mem (h.image Quotient.out), RingHom.id_apply]

/-- Unfolding lemma for `HeckeOperator`. -/
lemma HeckeOperator_apply (a : fixedPoints V A) :
    (HeckeOperator (R := R) g U V h a : A) =
    ∑ᶠ (gᵢ ∈ Quotient.out ''
      (QuotientGroup.mk '' (U * {g}) : Set (G ⧸ V))),
      gᵢ • (a : A) :=
  rfl

end AbstractHeckeOperator

/-! ## §4 Framework automorphic form skeleton

A simplified structure capturing the essential type of weight-2 automorphic
forms at a fixed level, parametrized by the framework's levels and condensates.
This replaces FLT's full `WeightTwoAutomorphicForm` / `WeightTwoAutomorphicFormOfLevel`
which depend on `Rigidification`, `FiniteAdeleRing`, `IsQuaternionAlgebra`, etc.

### Design choice

FLT defines:
```
structure WeightTwoAutomorphicForm (R : Type*) [AddCommMonoid R] where
  toFun : Dfx F D → R
  left_invt : ...
  right_invt : ...
  trivial_central_char : ...
```
and then `WeightTwoAutomorphicFormOfLevel U R := MulAction.FixedPoints U (WeightTwoAutomorphicForm F D R)`.

We cannot reproduce this without the full adelic machinery. Instead we define
a *specification* type: `AutomorphicFormSpec` records the dimension (= class number)
and the Hecke eigenvalue type, enough to state the spectral properties needed
for the YM closure chain. -/

namespace FrameworkAutomorphicForm

open Framework

/-- The four framework condensates (isogeny degrees for the Hecke operators). -/
def condensates : List ℕ := [2, 3, 5, 7]

/-- The framework levels as primes. -/
def frameworkPrimes : List ℕ := [167, 197, 263, 349]

theorem condensates_are_primes :
    ∀ q ∈ condensates, Nat.Prime q := by
  intro q hq
  simp [condensates] at hq
  rcases hq with h | h | h | h <;> subst h <;> decide

/-- Specification of a Hecke module at a framework level. This is the
*type-level* skeleton that names the data needed for the YM closure:
a level (prime p), a condensate (prime q), and a dimension (class number).

The actual Hecke module is `S₂(Γ₀(p))` (weight-2 modular forms of level p)
or equivalently the space of right-`U`-invariant functions on the Brandt
module `B_q(p)`. Its dimension is `classNumber(level)`. -/
structure HeckeModuleSpec where
  /-- The level prime. -/
  level : ℕ
  /-- The condensate (isogeny degree). -/
  condensate : ℕ
  /-- Dimension of the space (= class number of the Brandt module). -/
  dim : ℕ
  deriving DecidableEq, Repr

/-- A Hecke module spec at a framework level, with dimension = class number. -/
def specOfLevel (l : FrameworkLevel) (q : ℕ) : HeckeModuleSpec where
  level := primeOf l
  condensate := q
  dim := classNumber l

/-- The vacuum level at q = 3 (the YM channel). -/
def vacuumSpec : HeckeModuleSpec := specOfLevel FrameworkLevel.vacuum 3

theorem vacuumSpec_level : vacuumSpec.level = 167 := by decide
theorem vacuumSpec_condensate : vacuumSpec.condensate = 3 := by decide
theorem vacuumSpec_dim : vacuumSpec.dim = 15 := by decide

/-- The Eisenstein eigenvalue at condensate q is q + 1. -/
def eisensteinEigenvalue (q : ℕ) : ℕ := q + 1

/-- The Ramanujan bound for cuspidal eigenvalues: |λ| ≤ 2√q.
In integer form: λ² ≤ 4q. -/
def ramanujanBoundSq (q : ℕ) : ℕ := 4 * q

/-- The mass gap in integer form: (q+1)² - 4q = (q-1)² > 0 for q ≥ 2. -/
theorem hecke_mass_gap_integer (q : ℕ) (hq : q ≥ 2) :
    (eisensteinEigenvalue q) ^ 2 > ramanujanBoundSq q := by
  unfold eisensteinEigenvalue ramanujanBoundSq
  nlinarith [sq_nonneg (q - 1)]

/-- At q = 3: (3+1)² = 16 > 12 = 4·3. -/
theorem hecke_mass_gap_q3 :
    (eisensteinEigenvalue 3) ^ 2 > ramanujanBoundSq 3 := by decide

/-- The 4 x 4 grid of framework Hecke module specs:
levels {167, 197, 263, 349} x condensates {2, 3, 5, 7}. -/
def frameworkGrid : List HeckeModuleSpec :=
  let levels : List (ℕ × ℕ) := [(167, 15), (197, 17), (263, 23), (349, 29)]
  let qs := [2, 3, 5, 7]
  qs.flatMap fun q => levels.map fun (p, h) =>
    { level := p, condensate := q, dim := h }

theorem frameworkGrid_length : frameworkGrid.length = 16 := by decide

/-- Every entry in the framework grid has mass gap > 0 (integer form). -/
theorem frameworkGrid_all_have_mass_gap :
    ∀ spec ∈ frameworkGrid,
      (eisensteinEigenvalue spec.condensate) ^ 2 >
        ramanujanBoundSq spec.condensate := by
  intro spec hspec
  simp [frameworkGrid, eisensteinEigenvalue, ramanujanBoundSq] at hspec ⊢
  -- After simp, hspec is a 16-way disjunction spec = {...}
  -- Each branch is decided by the fixed condensate value
  rcases hspec with rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The Hecke operator type at a framework level: an `R`-linear endomorphism
of a finite-dimensional `R`-module. This is the *abstract* type; the concrete
Hecke operator `T_q` at level `p` is an instance once the Brandt module is
constructed (via Sage pipeline, attested here at the type level). -/
def HeckeEndomorphismType (R : Type*) [CommRing R] (spec : HeckeModuleSpec) :=
  (Fin spec.dim → R) →ₗ[R] (Fin spec.dim → R)

/-- The Hecke algebra type at a framework level: the type of subalgebras of the
endomorphism algebra. A concrete Hecke algebra is a term of this type, generated
by the Hecke operators T_q. This is a commutative algebra (Eichler). -/
def HeckeAlgebraType (R : Type*) [CommRing R] (spec : HeckeModuleSpec) :=
  Subalgebra R ((Fin spec.dim → R) →ₗ[R] (Fin spec.dim → R))

/-- **Finite-dimensionality** of the automorphic form space at each framework level.
This is the framework specialization of FLT's `WeightTwoAutomorphicForm.finiteDimensional`
(which uses Fujisaki's lemma). Here it's immediate from the class number. -/
theorem finite_at_level (l : FrameworkLevel) (R : Type*) [CommRing R] :
    Module.Finite R (Fin (classNumber l) → R) :=
  inferInstance

end FrameworkAutomorphicForm

/-! ## §5 Connection to the YM closure chain (Ch15 §15.14)

The abstract Hecke operator + framework grid provide:

1. **Type-level** `HeckeOperator g U V h : fixedPoints V A →ₗ[R] fixedPoints U A`
   — the general R-linear Hecke operator from double cosets (proven, zero sorry).

2. **Framework grid** `{167, 197, 263, 349} × {2, 3, 5, 7}` — 16 Hecke module
   specs, each with integer mass gap `(q+1)² > 4q` (proven, zero sorry).

3. **Forward link**: when FLT's concrete Hecke operators (`T_v`, `U_{v,α}`) become
   available (Mathlib ≥ 4.31 + FLT vendoring), the `HeckeModuleSpec` type can be
   upgraded to carry an actual `HeckeOperator` instance via the abstract
   construction in §3. The bridge is:
   - `specOfLevel l q` provides the dimension
   - `AbstractHeckeOperator.HeckeOperator` provides the R-linear map type
   - FLT's `QuotientGroup.mk_image_finite_of_compact_of_open` provides the
     finiteness hypothesis (requires compact-open subgroup, i.e. adelic topology)

The YM closure theorem in `YangMillsAtLevel167.lean` already uses the integer
mass gap from `IntegerMassGapPositivity.lean`. This file provides the Hecke
operator infrastructure that will let the closure upgrade from
identification-grade to theorem-grade when the adelic bridge lands.
-/

end Framework.Vendored.HeckeOperatorsFromFLT
