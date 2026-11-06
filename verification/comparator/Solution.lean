import Mathlib
import Theorems.Thm_RH_riemann_hypothesis

/-- Solution side: the same statement, proved by this tree's root `RH.riemann_hypothesis`.
Builds only once the root is proved; until then this file is the contract, not a check. -/
theorem RH_for_comparator : RiemannHypothesis :=
  RH.riemann_hypothesis
