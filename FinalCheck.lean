import Theorems.Thm_RH_riemann_hypothesis

/-!
# FinalCheck — the axiom gate

`lake build FinalCheck` passes exactly when the root `RH.riemann_hypothesis` depends on nothing beyond Lean's three
standard axioms. While the root is open (or any node below it carries `sorry`), `#print axioms` lists `sorryAx` and the
`#guard_msgs` below fails the build. The comparator (`verification/`, Linux) is the second half of Gate C.
-/

/-- info: 'RH.riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RH.riemann_hypothesis

/-- The gate is an executable only so that it is a build target without being a library root. -/
def main : IO Unit := pure ()
