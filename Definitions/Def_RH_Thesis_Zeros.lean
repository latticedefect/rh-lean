-- GENERATED definitions from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Zeros.lean@677706748 :: RiemannHypothesis.IsNontrivialZero, RiemannHypothesis.RiemannHypothesis
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/Zeros.lean; laid out at the pin as module RiemannHypothesis.Zeros = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Thesis

/-- A **nontrivial zero** of the Riemann zeta function: a zero lying in the
open critical strip `0 < Re s < 1`. -/
def IsNontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1

set_option linter.dupNamespace false in
/-- **The Riemann Hypothesis**, as the target proposition of this library:
every nontrivial zero of ζ has real part `½`. -/
def RiemannHypothesis : Prop :=
  ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2

end RH.Thesis
