-- GENERATED from thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Zeros.lean @ new-physics 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle: RiemannHypothesis, IsNontrivialZero; module docstring dropped; project imports -> Definitions.
-- Do not edit; regenerate.
import Mathlib.NumberTheory.LSeries.RiemannZeta


namespace RiemannHypothesis

/-- A **nontrivial zero** of the Riemann zeta function: a zero lying in the
open critical strip `0 < Re s < 1`. -/
def IsNontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1

-- the target Prop carries the library's own name by design
set_option linter.dupNamespace false in
/-- **The Riemann Hypothesis**, as the target proposition of this library:
every nontrivial zero of ζ has real part `½`. -/
def RiemannHypothesis : Prop :=
  ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2

end RiemannHypothesis
