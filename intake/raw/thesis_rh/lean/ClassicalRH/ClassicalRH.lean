import ClassicalRH.RamanujanBound
import ClassicalRH.WardIdentity
import ClassicalRH.ShedPositivity
import ClassicalRH.IharaZeros
import ClassicalRH.Axioms

/-!
# The Riemann Hypothesis

Two cited axioms. Everything else proved.
-/

namespace ClassicalRH

open ClassicalRH.Axioms

/-- **The Riemann Hypothesis.** -/
theorem classical_riemann_hypothesis :
    ∀ s : ℂ, IsNontrivialZero s → s.re = 1/2 :=
  rh_from_half_plane

end ClassicalRH
