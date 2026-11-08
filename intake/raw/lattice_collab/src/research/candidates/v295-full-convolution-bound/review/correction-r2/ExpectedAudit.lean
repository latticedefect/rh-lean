import ExpectedSurface

/-! Independently enumerate compiled ownership, including generated/private names. -/
run_cmd do
  let env ← Lean.getEnv
  let modules := env.header.moduleNames
  let moduleOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => modules[idx.toNat]!
    | none => `_current
  let candidate : Array Lean.Name := #[
    `FullConvolutionArithmetic, `FullConvolutionProduct, `FullConvolutionInverse,
    `FullConvolutionSupport, `FullConvolutionDescent, `FullConvolutionNormalization,
    `FullConvolutionRenewal, `FullConvolutionRenewalBound, `FullConvolutionConstants,
    `FullConvolutionMean, `FullConvolutionPrefixes, `FullConvolutionLog,
    `FullConvolutionAbel, `FullConvolutionKernel, `FullConvolutionBound]
  for (recordPrefix, ownedModules) in [("V295", candidate), ("V295_REVIEW", #[`ExpectedSurface])] do
    let owns := fun n => ownedModules.contains (moduleOf n)
    let mut names : Array Lean.Name := #[]
    let mut used : Lean.NameSet := {}
    for (name, ci) in env.constants.toList do
      if owns name then
        names := names.push name
        for dependency in ci.getUsedConstantsAsSet.toList do
          if !owns dependency then
            used := used.insert dependency
    for moduleName in ownedModules do
      let count := (names.filter fun n => moduleOf n == moduleName).size
      Lean.logInfo m!"{recordPrefix}_MODULE module={moduleName} count={count}"
    for name in names.qsort Lean.Name.lt do
      Lean.logInfo m!"{recordPrefix}_OWNED declaration={name} module={moduleOf name}"
      let axioms ← Lean.collectAxioms name
      let rendered := String.intercalate ", " ((axioms.qsort Lean.Name.lt).toList.map toString)
      Lean.logInfo m!"{recordPrefix}_AXIOMS declaration={name} axioms=[{rendered}]"
    for dependency in used.toList.toArray.qsort Lean.Name.lt do
      Lean.logInfo m!"{recordPrefix}_DIRECT declaration={dependency} module={moduleOf dependency}"
