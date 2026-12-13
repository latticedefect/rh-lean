module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.LogDeriv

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

end Finset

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
