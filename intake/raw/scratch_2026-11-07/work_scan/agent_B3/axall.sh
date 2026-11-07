#!/bin/sh
# usage: axall.sh Module.Name   -> theorems of that module depending on non-standard axioms (incl sorryAx)
cd /Users/tomblackburn/Developer/rh-lean
M=$1
cat > work_scan/agent_B3/ax_$M.lean <<EOF
import Lean
import $M
open Lean Meta Elab
run_meta do
  let env ← getEnv
  let some idx := env.getModuleIdx? \`$M | throwError "no module"
  let mut bad : Array String := #[]
  let mut cnt : Nat := 0
  for (nm, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? nm == some idx then
      match ci with
      | .thmInfo _ =>
        cnt := cnt + 1
        let ax ← collectAxioms nm
        let ax := ax.filter fun a => !([\`propext, \`Classical.choice, \`Quot.sound].contains a)
        if !ax.isEmpty then bad := bad.push s!"{nm} {ax}"
      | _ => pure ()
  logInfo s!"theorems={cnt} nonstd={bad.size}"
  for b in bad do logInfo b
EOF
LEAN_PATH=$PWD/work_scan/build:$(lake env printenv LEAN_PATH) $(lake env which lean) work_scan/agent_B3/ax_$M.lean 2>&1 | head -60
