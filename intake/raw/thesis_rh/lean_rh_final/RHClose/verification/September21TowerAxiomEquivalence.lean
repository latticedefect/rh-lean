import RiemannHypothesis.TowerLimit

/-!
The tower axiom's type is equivalent to Weil positivity at the same level.

`TowerLimit.stability_of_tower_limit` proves the forward direction: a limit of
nonnegatives is nonnegative. This file proves the converse, which is where the
existential collapses: a real is the limit of SOME nonnegative sequence exactly
when it is nonnegative, witnessed by the constant sequence.

Consequence: `TowerLimitIdentity x` carries no tower and no trace-formula
content. It is Weil positivity at level `x`, restated. This file does not
prove or disprove Weil positivity.
-/

namespace RHClose.Verification.TowerAxiomEquivalence

open Filter RiemannHypothesis RiemannHypothesis.TowerLimit

/-- The converse direction: Weil positivity supplies the tower identity with
the constant sequence as witness. -/
theorem towerLimitIdentity_of_weil_nonneg {x : ℝ}
    (h : ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g) :
    TowerLimitIdentity x := by
  intro g hg
  exact ⟨fun _ => weilForm x g, fun _ => h g hg, tendsto_const_nhds⟩

/-- Hence the axiom's type is exactly Weil positivity at that level. -/
theorem towerLimitIdentity_iff_weil_nonneg {x : ℝ} :
    TowerLimitIdentity x ↔ ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g := by
  constructor
  · intro h g hg
    obtain ⟨Q, hQ0, hQlim⟩ := h g hg
    exact ge_of_tendsto hQlim (Eventually.of_forall hQ0)
  · exact towerLimitIdentity_of_weil_nonneg

end RHClose.Verification.TowerAxiomEquivalence

#print axioms RHClose.Verification.TowerAxiomEquivalence.towerLimitIdentity_of_weil_nonneg
#print axioms RHClose.Verification.TowerAxiomEquivalence.towerLimitIdentity_iff_weil_nonneg
