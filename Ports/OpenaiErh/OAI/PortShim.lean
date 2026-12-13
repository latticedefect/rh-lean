module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.Data.Complex.Basic

/-!
# PORT: names that openai/math's pin (Lean v4.34.1, Mathlib d13f23b7) has and this repository's (v4.33.1, 0df444a) lacks

Each is stated as its uses in the copied files require and proved from the lemma our pin has under another name.
-/

@[expose] public section

-- PORT: their `ite_eq_left`, our `if_pos`.
theorem ite_eq_left {α : Sort*} {c : Prop} {inst : Decidable c} {t e : α} (h : c) : @ite α c inst t e = t :=
  @if_pos c inst h α t e

-- PORT: their `ite_eq_right`, our `if_neg`.
theorem ite_eq_right {α : Sort*} {c : Prop} {inst : Decidable c} {t e : α} (h : ¬c) : @ite α c inst t e = e :=
  @if_neg c inst h α t e

-- PORT: their `dite_eq_left`, our `dif_pos`.
theorem dite_eq_left {α : Sort*} {c : Prop} {inst : Decidable c} {t : c → α} {e : ¬c → α} (h : c) :
    @dite α c inst t e = t h := @dif_pos c inst h α t e

-- PORT: their `dite_eq_right`, our `dif_neg`.
theorem dite_eq_right {α : Sort*} {c : Prop} {inst : Decidable c} {t : c → α} {e : ¬c → α} (h : ¬c) :
    @dite α c inst t e = e h := @dif_neg c inst h α t e

namespace Finset

-- PORT: their `Finset.prod_le_prod₀`, our `Finset.prod_le_prod`.
theorem prod_le_prod₀ {ι R : Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R]
    {f g : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  prod_le_prod h0 h1

-- PORT: their `Finset.prod_le_one₀`, our `Finset.prod_le_one`.
theorem prod_le_one₀ {ι R : Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R]
    {f : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 :=
  prod_le_one h0 h1

-- PORT: their `Finset.one_le_prod₀`, our `Finset.one_le_prod`.
theorem one_le_prod₀ {ι R : Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R]
    {f : ι → R} {s : Finset ι} (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  one_le_prod hf

end Finset

-- PORT: their `MvPolynomial.monomial_mul_monomial`, our `MvPolynomial.monomial_mul`.
theorem MvPolynomial.monomial_mul_monomial {σ R : Type*} [CommSemiring R] {s s' : σ →₀ ℕ} {a b : R} :
    MvPolynomial.monomial s a * MvPolynomial.monomial s' b = MvPolynomial.monomial (s + s') (a * b) :=
  MvPolynomial.monomial_mul

-- PORT: their `Complex.isIntegral_I`, absent at our pin; `I⁴ = 1`.
theorem Complex.isIntegral_I (R : Type*) [CommRing R] [Algebra R ℂ] : IsIntegral R Complex.I :=
  IsIntegral.of_pow (n := 4) (by norm_num) (by rw [Complex.I_pow_four]; exact isIntegral_one)

-- PORT: their `AddSubgroup.isClosed_of_discreteTopology`, our `AddSubgroup.isClosed_of_discrete`.
theorem AddSubgroup.isClosed_of_discreteTopology {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] {H : AddSubgroup G} [DiscreteTopology H] : IsClosed (H : Set G) :=
  AddSubgroup.isClosed_of_discrete

-- PORT: their `Finsupp.mapDomain_apply_of_injective`, our `Finsupp.mapDomain_apply`.
theorem Finsupp.mapDomain_apply_of_injective {α β M : Type*} [AddCommMonoid M] {f : α → β}
    (hf : Function.Injective f) (x : α →₀ M) (a : α) : Finsupp.mapDomain f x (f a) = x a :=
  Finsupp.mapDomain_apply hf x a

-- PORT: their `finprod_le_finprod₀`, our `finprod_le_finprod`.
theorem finprod_le_finprod₀ {α M : Type*} [CommMonoidWithZero M] [PartialOrder M] [ZeroLEOneClass M] [PosMulMono M]
    {f g : α → M} (hf : Function.HasFiniteMulSupport f) (hf₀ : ∀ a, 0 ≤ f a) (hg : Function.HasFiniteMulSupport g)
    (h : f ≤ g) : ∏ᶠ a, f a ≤ ∏ᶠ a, g a :=
  finprod_le_finprod hf hf₀ hg h

section LogDeriv

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']

-- PORT: their `logDeriv_fun_mul`, our `logDeriv_mul` (already in the `fun z => f z * g z` form).
theorem logDeriv_fun_mul {f g : 𝕜 → 𝕜'} (x : 𝕜) (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hdf : DifferentiableAt 𝕜 f x) (hdg : DifferentiableAt 𝕜 g x) :
    logDeriv (fun z => f z * g z) x = logDeriv f x + logDeriv g x :=
  logDeriv_mul x hf hg hdf hdg

-- PORT: their `logDeriv_fun_prod`, our `logDeriv_prod` (already in the `∏ i ∈ s, f i ·` form).
theorem logDeriv_fun_prod {ι : Type*} {s : Finset ι} {f : ι → 𝕜 → 𝕜'} {x : 𝕜} (hf : ∀ i ∈ s, f i x ≠ 0)
    (hd : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) x) :
    logDeriv (∏ i ∈ s, f i ·) x = ∑ i ∈ s, logDeriv (f i) x :=
  logDeriv_prod hf hd

end LogDeriv
