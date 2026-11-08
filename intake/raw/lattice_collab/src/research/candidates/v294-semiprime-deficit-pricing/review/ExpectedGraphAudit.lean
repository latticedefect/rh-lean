import ExpectedGraphSurface

#check @V294Review.G1
#check @V294Review.G2
#check @V294Review.L
#check @V294Review.SG1
#check @V294Review.SG2
#check @V294Review.SL

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! == `ExpectedGraphSurface then
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V294_REVIEW_OWNED declaration={name} module=ExpectedGraphSurface"
    let axioms ← Lean.collectAxioms name
    Lean.logInfo m!"V294_REVIEW_AXIOMS declaration={name} axioms={axioms.qsort Lean.Name.lt |>.toList}"
