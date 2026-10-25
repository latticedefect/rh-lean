import Lean
import RiemannHypothesis.Closed
import RiemannHypothesis.TheSwing
import RiemannHypothesis.TheClose
import RiemannHypothesis.KappaNoncollapsing
import RiemannHypothesis.LeeYangBridge
import RiemannHypothesis.PolyaTransform
import RiemannHypothesis.PairCorrelationKey
import RiemannHypothesis.BrandtTowerWitness
import RiemannHypothesis.FiniteBornPositivity
open Lean Elab Command

elab "#proofpath " id:ident : command => do
  let env ← getEnv
  let n := id.getId
  let some _ := env.find? n | throwError "unknown {n}"
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[n]
  let mut projMods : NameSet := {}
  let mut nProj : Nat := 0
  let mut axioms : Array Name := #[]
  let mut sorries : Bool := false
  while stack.size > 0 do
    let c := stack.back!
    stack := stack.pop
    if visited.contains c then continue
    visited := visited.insert c
    let some ci := env.find? c | continue
    let modName : Name := match env.getModuleIdxFor? c with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `_scratch
    let root := modName.getRoot
    let isProj := root == `RiemannHypothesis || root == `ClassicalRH || root == `PrimeNumberTheoremAnd
    if c == ``sorryAx then sorries := true
    match ci with
    | .axiomInfo _ => if c != ``propext && c != ``Classical.choice && c != ``Quot.sound then axioms := axioms.push c
    | _ => pure ()
    if isProj then
      nProj := nProj + 1
      projMods := projMods.insert modName
      for u in ci.getUsedConstantsAsSet.toList do
        if !visited.contains u then stack := stack.push u
    else if modName == `_scratch then
      for u in ci.getUsedConstantsAsSet.toList do
        if !visited.contains u then stack := stack.push u
  let mods := projMods.toList.map (·.toString) |>.toArray.qsort (· < ·)
  logInfo m!"PATH {n} | project decls: {nProj} | modules: {mods.size} | axioms: {axioms} | sorryAx: {sorries}\n{String.intercalate ", " mods.toList}"

#proofpath RiemannHypothesis.Closed.riemann_hypothesis_closed_ours
#proofpath RiemannHypothesis.TheSwing.stability_iff_rh
#proofpath RiemannHypothesis.weil_criterion_windows_proved
#proofpath RiemannHypothesis.AnnihilatorAssembly.domination_annihilator
#proofpath RiemannHypothesis.Assembly.explicit_formula_windows_weighted
#proofpath RiemannHypothesis.TheSwing.exists_stability_region_unconditional
#proofpath RiemannHypothesis.TheClose.stability_of_step_closure
#proofpath RiemannHypothesis.KappaNoncollapsing.rh_of_kappaLaw
#proofpath RiemannHypothesis.LeeYangBridge.rh_of_leeYangRepresentation
#proofpath RiemannHypothesis.PolyaKernel.polyaTransform_holds
#proofpath RiemannHypothesis.PolyaKernel.groundEnergy_le_tail_unconditional
#proofpath RiemannHypothesis.PairCorrelationKey.keyProposition_holds_of
#proofpath RiemannHypothesis.BrandtTowerWitness.rh_of_scaffolds_deep
#proofpath RiemannHypothesis.FiniteBornPositivity.rh_of_born_scaffold
#proofpath RiemannHypothesis.TowerLimitClosed.riemann_hypothesis_of_atomic
#proofpath RiemannHypothesis.rh_from_geometric
#proofpath RiemannHypothesis.riemann_hypothesis_via_physics
