import Architect
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-- The root. Mathlib's `RiemannHypothesis` (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean` at `0df444a`):
every zero `s` of `riemannZeta` that is not a trivial zero `-2 (n+1)` and is not `1` has real part `1/2`.
Nothing is restated: the constant is Mathlib's. -/
@[blueprint "thm:rh"]
theorem RH.riemann_hypothesis : RiemannHypothesis := by sorry
