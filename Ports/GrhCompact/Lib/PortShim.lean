import Mathlib

/-! PORT: not part of grh-compact. Names of grh-compact's Mathlib (`56a00585`) that our pin (`0df444a`) spells
differently, stated as theirs and proved from ours; a ported file that uses one imports this module (one `-- PORT:` line). -/

/-- `HasUniqueDiv` at grh-compact's pin (2026-09-29) is our `IsAddTorsionFree`: the same single field
`nsmul_right_injective ⦃n⦄ (hn : n ≠ 0) : Injective (n • ·)`. -/
abbrev HasUniqueDiv (M : Type*) [AddMonoid M] : Prop := IsAddTorsionFree M

/-- `HasUniqueDiv.of_isTorsionFree` at grh-compact's pin is our `IsAddTorsionFree.of_isTorsionFree`. -/
alias HasUniqueDiv.of_isTorsionFree := IsAddTorsionFree.of_isTorsionFree

/-- The later name of `MonoidHom.tendsto_coe_cofinite_of_discrete` (the additive ones are in `Base.lean`). -/
alias MonoidHom.tendsto_coe_cofinite_of_isDiscrete := MonoidHom.tendsto_coe_cofinite_of_discrete

/-- The later name of `Subgroup.tendsto_coe_cofinite_of_discrete`. -/
alias Subgroup.tendsto_coe_cofinite_of_isDiscrete := Subgroup.tendsto_coe_cofinite_of_discrete

/-- Their `WithZero.inv_exp` (`@[simp]` at grh-compact's pin, where `exp_neg` is not simp): our `WithZero.exp_neg`
reversed. Not `@[simp]` here, where `exp_neg` is: both would loop. Their files only switch it off
(`attribute [-simp] WithZero.inv_exp`, `simp [-WithZero.inv_exp]`), which on a non-simp lemma is a warning. -/
lemma WithZero.inv_exp {G : Type*} [AddGroup G] (a : G) : (exp a)⁻¹ = exp (-a) := (exp_neg a).symm

open TensorProduct in
/-- Their `TensorProduct.inductionOn` (cases `tmul` and `add`; the zero case is `tmul 0 0`), the induction eliminator
at grh-compact's pin; ours has `TensorProduct.induction_on` with a zero case. -/
@[elab_as_elim, induction_eliminator]
protected theorem TensorProduct.inductionOn {R : Type*} [CommSemiring R] {M N : Type*} [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive <| x ⊗ₜ[R] y)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by have h := tmul 0 0; rwa [zero_tmul] at h) tmul add

/-- Their `LinearMap.coe_add : ⇑(f + g) = ⇑f + ⇑g` (`@[simp]` at grh-compact's pin); at ours no simp lemma has this
statement (only the pointwise `LinearMap.add_apply`). Not `@[simp]` here; their files only switch it off. -/
protected theorem LinearMap.coe_add {R R₂ M M₂ : Type*} [Semiring R] [Semiring R₂] [AddCommMonoid M]
    [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {σ₁₂ : R →+* R₂} (f g : M →ₛₗ[σ₁₂] M₂) :
    ⇑(f + g) = ⇑f + ⇑g := rfl

namespace CategoryTheory.Functor.Elements

universe w v u

variable {C : Type u} [Category.{v} C] {F : C ⥤ Type w}

/-- Their `Functor.Elements.obj` (a field: at grh-compact's pin `Functor.Elements` is a structure `{obj : C} (val : F.obj obj)`);
ours is the Σ-type `Σ c, F.obj c`, so it is `Sigma.fst`. -/
abbrev obj (x : F.Elements) : C := x.1

/-- Their `Functor.Elements.val`; ours `Sigma.snd`. -/
abbrev val (x : F.Elements) : F.obj x.obj := x.2

/-- Their constructor `Functor.Elements.mk {obj : C} (val : F.obj obj)`; ours `Sigma.mk obj val`. -/
abbrev mk {obj : C} (val : F.obj obj) : F.Elements := ⟨obj, val⟩

end CategoryTheory.Functor.Elements

/-- Their `Set.equivOfEq (h : s = t) : s ≃ t` (2026-08-29 at their pin); ours `Equiv.setCongr`. -/
abbrev Set.equivOfEq {α : Type*} {s t : Set α} (h : s = t) : s ≃ t := Equiv.setCongr h

/-- Their `Finset.prod_le_prod₀ (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i)`; ours `Finset.prod_le_prod`
(same statement and argument names, in `Algebra/Order/BigOperators/GroupWithZero/Finset.lean` at both pins). -/
theorem Finset.prod_le_prod₀ {ι R : Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R]
    {f g : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := Finset.prod_le_prod h0 h1

/-- Their `MvPowerSeries.inv_pow : φ⁻¹ ^ n = (φ ^ n)⁻¹` (`@[simp]` at grh-compact's pin, `RingTheory/MvPowerSeries/Inverse.lean`);
at ours no lemma has this statement. Not `@[simp]` here, so our simp set is unchanged; their files only switch it off
(`simp [-MvPowerSeries.inv_pow]`), which on a non-simp lemma is a warning. Their proof, with `simp` for the zero case (their
`inv_one` comes from an instance their pin defines). -/
protected theorem MvPowerSeries.inv_pow {σ k : Type*} [Field k] (φ : MvPowerSeries σ k) :
    ∀ n : ℕ, φ⁻¹ ^ n = (φ ^ n)⁻¹
  | 0 => by rw [pow_zero, pow_zero]; simp
  | n + 1 => by rw [pow_succ', pow_succ, MvPowerSeries.inv_pow, MvPowerSeries.mul_inv_rev]

/-- Their `Finset.prod_lt_prod_of_nonempty₀ (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) (h_ne : s.Nonempty)`;
ours `Finset.prod_lt_prod_of_nonempty` (same statement and argument names, in
`Algebra/Order/BigOperators/GroupWithZero/Finset.lean` at both pins; their unprimed name is the ordered-group lemma). -/
theorem Finset.prod_lt_prod_of_nonempty₀ {ι R : Type*} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R]
    [PosMulStrictMono R] [Nontrivial R] {f g : ι → R} {s : Finset ι} (hf : ∀ i ∈ s, 0 < f i)
    (hfg : ∀ i ∈ s, f i < g i) (h_ne : s.Nonempty) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := Finset.prod_lt_prod_of_nonempty hf hfg h_ne

/-- Their `LinearMap.baseChange_eq_lTensor : (f.baseChange A : A ⊗ M → A ⊗ N) = f.lTensor A`; ours
`LinearMap.baseChange_eq_ltensor` (same statement, `LinearAlgebra/TensorProduct/Tower.lean` at both pins; renamed at theirs
2026-09-28). -/
alias LinearMap.baseChange_eq_lTensor := LinearMap.baseChange_eq_ltensor
