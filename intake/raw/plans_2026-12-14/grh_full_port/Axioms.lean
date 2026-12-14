import New.Main

/-! The top of grh-compact's proof (Alpöge's, rewritten), built in the tree from `Ports/GrhCompact`. The five theorems of
their `src/Main.lean` are the terms below; `New.zeta_zeros_on_line New.grh` has Mathlib's type `RiemannHypothesis`. -/

example : RiemannHypothesis := New.zeta_zeros_on_line New.grh
example : DirichletLNonvanishingRightOfHalf := New.grh
example : DirichletLZerosOnLine := New.zeros_on_line New.grh

/-- The type of the tree's GRH root `RH.generalized_riemann_hypothesis` (`Theorems/Thm_RH_generalized_riemann_hypothesis.lean`),
copied verbatim: `New.grh` has it. -/
example : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 := New.grh

#print axioms New.grh
#print axioms New.zeta_zeros_on_line
#print axioms New.zeros_on_line
#print axioms star_inequality
#print axioms eventually_primeError_le_rpow
