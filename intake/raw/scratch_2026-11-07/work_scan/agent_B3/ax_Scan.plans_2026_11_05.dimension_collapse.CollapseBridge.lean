import Lean
import Scan.plans_2026_11_05.dimension_collapse.CollapseBridge
open Lean Meta Elab
run_meta do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Scan.plans_2026_11_05.dimension_collapse.CollapseBridge | throwError "no module"
  let mut bad : Array String := #[]
  let mut cnt : Nat := 0
  for (nm, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? nm == some idx then
      match ci with
      | .thmInfo _ =>
        cnt := cnt + 1
        let ax ← collectAxioms nm
        let ax := ax.filter fun a => !([`propext, `Classical.choice, `Quot.sound].contains a)
        if !ax.isEmpty then bad := bad.push s!"{nm} {ax}"
      | _ => pure ()
  logInfo s!"theorems={cnt} nonstd={bad.size}"
  for b in bad do logInfo b
