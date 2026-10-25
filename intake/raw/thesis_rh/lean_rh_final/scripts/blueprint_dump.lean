import RiemannHypothesis.Closed
import RiemannHypothesis.FiniteBornPositivity
import RiemannHypothesis.PhotonFlow
import RiemannHypothesis.TheSwing
import RiemannHypothesis.ConnesChainA
import RiemannHypothesis.GroundState
open Lean

def isProject (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "RiemannHypothesis" || s.startsWith "ClassicalRH" || s.startsWith "PrimeNumberTheoremAnd"

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]!).toString
  | none => "<current>"

/-- BFS over project constants from the roots; print one line per constant:
kind|name|module|usesSorry|proofDeps(;)|typeDeps(;) -/
def dump (roots : List Name) : CoreM Unit := do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut queue : Array Name := roots.toArray
  let mut out : Array String := #[]
  while h : queue.size > 0 do
    let n := queue[queue.size - 1]
    queue := queue.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => out := out.push s!"missing|{n}|?|false||"
    | some ci =>
      let tdeps := ci.type.getUsedConstants
      let pdeps := match ci.value? with
        | some v => v.getUsedConstants
        | none => #[]
      let usesSorry := (pdeps.contains ``sorryAx) || (tdeps.contains ``sorryAx)
      let pP := pdeps.filter isProject
      let tP := tdeps.filter isProject
      let allAx := (pdeps ++ tdeps).filter (fun d => !isProject d && d != ``sorryAx &&
        (match env.find? d with | some (.axiomInfo _) => true | _ => false))
      out := out.push s!"{kindOf ci}|{n}|{moduleOf env n}|{usesSorry}|{String.intercalate ";" (pP.toList.map toString)}|{String.intercalate ";" (tP.toList.map toString)}|{String.intercalate ";" (allAx.toList.map toString)}"
      for d in pP ++ tP do
        if !seen.contains d then queue := queue.push d
  for l in out do IO.println l

#eval dump [
  ``RiemannHypothesis.Closed.riemann_hypothesis_closed_ours,
  ``RiemannHypothesis.Closed.riemann_hypothesis_closed_tower,
  ``RiemannHypothesis.Closed.riemann_hypothesis_closed,
  ``RiemannHypothesis.TheSwing.the_price,
  ``RiemannHypothesis.TheSwing.stability_iff_rh,
  ``RiemannHypothesis.BrandtTowerWitness.rh_of_scaffolds_deep,
  ``RiemannHypothesis.BrandtTowerWitness.rh_of_scaffolds,
  ``RiemannHypothesis.FiniteBornPositivity.rh_of_born_scaffold,
  ``RiemannHypothesis.TowerLimitClosed.riemann_hypothesis_of_atomic,
  ``RiemannHypothesis.TowerLimitClosed.atomic_zero_side,
  ``RiemannHypothesis.riemann_hypothesis_of_four_legs,
  ``RiemannHypothesis.ConnesChainA.riemann_hypothesis_of_faithful_teeth,
  ``RiemannHypothesis.PinningWire.riemann_hypothesis_of_teeth,
  ``RiemannHypothesis.GroundState.groundState_iff_rh,
  ``RiemannHypothesis.PhotonFlow.flowOp_tendsto_photonProj
]
