import ExpectedSurfacePF

/-! Audit every constant owned by the independently authored expected surface,
including generated declarations. This file does not add mathematical facts. -/
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! == `ExpectedSurfacePF then
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V291PF_REVIEW_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
