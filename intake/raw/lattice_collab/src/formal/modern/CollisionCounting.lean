import Mathlib

/-!
Finite collision bookkeeping. This is an intermediate lemma; the
actual octavian instantiation is in CollisionNormalization.lean.
-/
namespace DesertCollisionCounting

noncomputable def matchingPairs {α : Type*} (S : Finset α)
    (R : α → α → Prop) : Finset (α × α) := by
  classical
  exact (S ×ˢ S).filter (fun p => R p.1 p.2)

theorem two_card_le_matchingPairs {α : Type*} (S : Finset α)
    (R : α → α → Prop) (i : α → α)
    (hstay : ∀ x ∈ S, i x ∈ S)
    (hne : ∀ x ∈ S, x ≠ i x)
    (hrefl : ∀ x ∈ S, R x x)
    (hi : ∀ x ∈ S, R x (i x)) :
    2 * S.card ≤ (matchingPairs S R).card := by
  classical
  let D := S.image (fun x => (x, x))
  let A := S.image (fun x => (x, i x))
  have hdcard : D.card = S.card := by
    apply Finset.card_image_of_injective
    intro x y h
    exact congrArg Prod.fst h
  have hacard : A.card = S.card := by
    apply Finset.card_image_of_injective
    intro x y h
    exact congrArg Prod.fst h
  have hdis : Disjoint D A := by
    apply Finset.disjoint_left.mpr
    intro p hpD hpA
    obtain ⟨x, hx, hxp⟩ := Finset.mem_image.mp hpD
    obtain ⟨y, hy, hyp⟩ := Finset.mem_image.mp hpA
    have heq : (x, x) = (y, i y) := hxp.trans hyp.symm
    have hxy : x = y := congrArg Prod.fst heq
    have hxx : x = i y := congrArg Prod.snd heq
    exact hne y hy (hxy.symm.trans hxx)
  have hsub : D ∪ A ⊆ matchingPairs S R := by
    intro p hp
    rcases Finset.mem_union.mp hp with hd | ha
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      simp only [matchingPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hx⟩, hrefl x hx⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      simp only [matchingPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hstay x hx⟩, hi x hx⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hdcard, hacard] at hcard
  omega

theorem two_le_normalized_pair_count {α : Type*} (S : Finset α)
    (R : α → α → Prop) (i : α → α) (hneS : S.Nonempty)
    (hstay : ∀ x ∈ S, i x ∈ S)
    (hne : ∀ x ∈ S, x ≠ i x)
    (hrefl : ∀ x ∈ S, R x x)
    (hi : ∀ x ∈ S, R x (i x)) :
    (2 : ℝ) ≤ (matchingPairs S R).card / (S.card : ℝ) := by
  have hp : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr hneS
  apply (le_div_iff₀ hp).mpr
  exact_mod_cast two_card_le_matchingPairs S R i hstay hne hrefl hi

end DesertCollisionCounting

#print axioms DesertCollisionCounting.two_card_le_matchingPairs
#print axioms DesertCollisionCounting.two_le_normalized_pair_count
