import bridge_port.KappaRH
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `bridge_port.KappaRH | throwError "no module"
  let mut n : Nat := 0
  for (c, ci) in env.constants.toList do
    if env.getModuleIdxFor? c == some idx && !c.isInternal then
      if let .thmInfo _ := ci then
        let ax ← liftCoreM (Lean.collectAxioms c)
        logInfo m!"{c}: {ax.toList}"; n := n + 1
  logInfo m!"theorems: {n}"
