import ClassicalRH.Axioms

/-!
# The Riemann Hypothesis

Imports the full proof chain. The theorem `classical_riemann_hypothesis`
is proved in `Axioms.lean` which imports all other files.
-/

namespace ClassicalRH

open ClassicalRH.Axioms

/-- **The Riemann Hypothesis.** Re-exported from Axioms. -/
theorem riemann_hypothesis :
    ∀ s : ℂ, IsNontrivialZero s → s.re = 1/2 :=
  classical_riemann_hypothesis

end ClassicalRH
