import Theorems.Thm_RH_riemann_hypothesis
import Theorems.Thm_RH_generalized_riemann_hypothesis

/-!
# FinalCheck — the axiom gate

`lake build FinalCheck` passes exactly when both roots, `RH.riemann_hypothesis` (Mathlib's `RiemannHypothesis`) and
`RH.generalized_riemann_hypothesis` (GRH for Dirichlet `L`-functions right of the critical line), depend on nothing beyond
Lean's three standard axioms. While a root is open (or any node below it carries `sorry`), `#print axioms` lists `sorryAx`
and the `#guard_msgs` below fails the build. The comparator (`verification/`, Linux) is the second half of Gate C.
-/

/-- info: 'RH.riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RH.riemann_hypothesis

/-- info: 'RH.generalized_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RH.generalized_riemann_hypothesis

/-- The gate is an executable only so that it is a build target without being a library root. -/
def main : IO Unit := pure ()
