import RiemannHypothesis.TheSwing
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace RH.Window

/-- The thesis's RH gives our leaf exactly (`RH.zeta_ne_zero_of_half_lt_re`'s statement). -/
theorem leaf_of_thesisRH (h : RiemannHypothesis.RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  intro s hs hz
  rcases lt_or_ge s.re 1 with h1 | h1
  · have := h s ⟨hz, by linarith, h1⟩; linarith
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz

/-- **What we think, as a door into the leaf.** If Weil's window form is a squared norm (a "definite double": a real
inner-product space `H` and maps `V x` from windows into `H`, `W_x(g) = ‖V x g‖²` at every level), then ζ has no zero
with real part `> 1/2`. -/
theorem zeta_ne_zero_of_definite_double (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℝ → (ℝ → ℝ) → H)
    (hV : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RiemannHypothesis.IsWindow x g →
      RiemannHypothesis.weilForm x g = ‖V x g‖ ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  leaf_of_thesisRH (RiemannHypothesis.TheSwing.stability_iff_rh.mp fun x hx g hg => by
    rw [hV x hx g hg]; positivity)

/-- The same with a non-negative remainder. -/
theorem zeta_ne_zero_of_square_plus_nonneg (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℝ → (ℝ → ℝ) → H) (R : ℝ → (ℝ → ℝ) → ℝ)
    (hR : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RiemannHypothesis.IsWindow x g → 0 ≤ R x g)
    (hV : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RiemannHypothesis.IsWindow x g →
      RiemannHypothesis.weilForm x g = ‖V x g‖ ^ 2 + R x g) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  leaf_of_thesisRH (RiemannHypothesis.TheSwing.stability_iff_rh.mp fun x hx g hg => by
    rw [hV x hx g hg]; have := hR x hx g hg; positivity)

/-- Tightness: RH gives window positivity at every level (the door's hypothesis is exactly RH). -/
theorem windowPositivity_of_rh (h : RiemannHypothesis.RiemannHypothesis) :
    ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RiemannHypothesis.IsWindow x g → 0 ≤ RiemannHypothesis.weilForm x g :=
  RiemannHypothesis.TheSwing.stability_iff_rh.mpr h

#print axioms leaf_of_thesisRH
#print axioms zeta_ne_zero_of_definite_double
#print axioms zeta_ne_zero_of_square_plus_nonneg
#print axioms windowPositivity_of_rh

end RH.Window
