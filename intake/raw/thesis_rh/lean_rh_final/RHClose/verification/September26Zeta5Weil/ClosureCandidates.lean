import RHClose.Zeta5WeilTransfer
import RiemannHypothesis.FiniteBornPositivity
import RiemannHypothesis.ScatteringRigidity
import RiemannHypothesis.Retirement
import Lean.Util.CollectAxioms

/-!
Read-only dependency audit of existing declarations that claim full-window
stability. The anonymous examples test exact type compatibility; their
presence is not a claim of an axiom-free RH proof. The original named
suppliers' complete axiom reports below determine their status.
-/

open RiemannHypothesis

example : StabilityHypothesis :=
  FiniteBornPositivity.stabilityHypothesis_of_scaffolds_born

example : StabilityHypothesis :=
  BrandtTowerWitness.stabilityHypothesis_of_scaffolds

example : StabilityHypothesis :=
  BrandtTowerWitness.stabilityHypothesis_of_scaffolds_deep

example : StabilityHypothesis :=
  ScatteringRigidity.scattering_route_pinning_lemma

#print axioms RiemannHypothesis.FiniteBornPositivity.stabilityHypothesis_of_scaffolds_born
#print axioms RiemannHypothesis.BrandtTowerWitness.stabilityHypothesis_of_scaffolds
#print axioms RiemannHypothesis.BrandtTowerWitness.stabilityHypothesis_of_scaffolds_deep
#print axioms RiemannHypothesis.ScatteringRigidity.scattering_route_pinning_lemma
#print axioms RiemannHypothesis.stability_from_geometric
#print axioms RiemannHypothesis.stability_via_transport_sorry
#print axioms RiemannHypothesis.TheSwing.stability_iff_rh

/- Search the loaded compiled environment by conclusion type, not comments
or file names. Report the complete type and actual kernel dependencies. -/
open Lean in
set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  let rec conclusion (e : Expr) : Expr :=
    match e with
    | .forallE _ _ body _ => conclusion body
    | .mdata _ body => conclusion body
    | _ => e
  let mut count := 0
  for (name, info) in env.constants.toList do
    let root := name.toString
    if root.startsWith "RHClose." || root.startsWith "RiemannHypothesis." ||
        root.startsWith "ClassicalRH." then
      let result := (conclusion info.type).getAppFn
      if result.isConstOf ``RiemannHypothesis.StabilityHypothesis ||
          result.isConstOf ``RiemannHypothesis.RiemannHypothesis then
        let axioms ← collectAxioms name
        logInfo m!"CANDIDATE {name}\nTYPE {info.type}\nAXIOMS {axioms}"
        count := count + 1
  logInfo m!"COMPILED_CONCLUSION_SEARCH_COUNT {count}"
