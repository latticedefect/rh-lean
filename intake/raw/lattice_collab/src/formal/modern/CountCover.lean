import LatticeBox
import FiniteCover

noncomputable section
namespace DesertOctavian.V169
open scoped BigOperators
open Classical

/-- Overlapping pieces are counted by a finite upper sum, not treated as a
partition. All coordinates are the original integer pair coordinates. -/
theorem finite_cover_card_le {A : Type*} [Fintype A]
    (n : ℕ) (hn : 1 ≤ n) (N : ℕ)
    (raw : A → V164.PairR) (z : A → V164.PairCoord → ℤ)
    (hraw : Function.Injective raw)
    (hz : ∀ a c, V164.pairCoordinates (raw a) c = (z a c : ℝ))
    (hbound : ∀ a c, |(z a c : ℝ)| ≤ 12 * Real.sqrt (n : ℝ))
    (piece : Fin N → Set V164.PairR) (axes : Fin N → Finset V164.PairCoord)
    (hcover : ∀ a, ∃ r, raw a ∈ piece r)
    (haxes : ∀ r, (axes r).card ≤ 4)
    (hinj : ∀ r, Set.InjOn (V168.originalProjection (axes r)) (piece r)) :
    (Fintype.card A : ℝ) ≤ (N : ℝ) * (27 : ℝ) ^ 4 * (n : ℝ) ^ 2 := by
  let B (r : Fin N) := {a : A // raw a ∈ piece r}
  have hsum : (Fintype.card A : ℝ) ≤ ∑ r : Fin N, (Fintype.card (B r) : ℝ) := by
    have hsurj : Function.Surjective (fun x : (r : Fin N) × B r => x.2.val) := by
      intro a
      obtain ⟨r, hr⟩ := hcover a
      exact ⟨⟨r, ⟨a, hr⟩⟩, rfl⟩
    have h := Fintype.card_le_of_surjective _ hsurj
    rw [Fintype.card_sigma] at h
    exact_mod_cast h
  have hpiece (r : Fin N) :
      (Fintype.card (B r) : ℝ) ≤ (27 : ℝ) ^ 4 * (n : ℝ) ^ 2 := by
    let f : B r → (axes r → ℤ) := fun a i => z a.val i.val
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply hraw
      apply hinj r a.property b.property
      funext i
      change V164.pairCoordinates (raw a.val) i.val =
        V164.pairCoordinates (raw b.val) i.val
      rw [hz, hz]
      exact_mod_cast (congrFun hab i)
    apply card_le_box_four f hf (by simpa using haxes r) n hn
    intro a i
    exact hbound a.val i.val
  calc
    (Fintype.card A : ℝ) ≤ ∑ r : Fin N, (Fintype.card (B r) : ℝ) := hsum
    _ ≤ ∑ _r : Fin N, (27 : ℝ) ^ 4 * (n : ℝ) ^ 2 :=
      Finset.sum_le_sum fun r _ => hpiece r
    _ = (N : ℝ) * (27 : ℝ) ^ 4 * (n : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end DesertOctavian.V169
