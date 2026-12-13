module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# PORT: names that openai/math's pin (Lean v4.34.1, Mathlib d13f23b7) has and this repository's (v4.33.1, 0df444a) lacks

Each is stated as its uses in the copied files require and proved from the lemma our pin has under another name.
-/

@[expose] public section

-- PORT: their `ite_eq_left`, our `if_pos`.
theorem ite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := if_pos h

-- PORT: their `ite_eq_right`, our `if_neg`.
theorem ite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := if_neg h

-- PORT: their `dite_eq_left`, our `dif_pos`.
theorem dite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h

-- PORT: their `dite_eq_right`, our `dif_neg`.
theorem dite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h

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
