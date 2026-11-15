import V319Theta

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modules : List Lean.Name := [`V319Theta]
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modules.contains moduleNames[idx.toNat]! then
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"PUBLICATION_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
