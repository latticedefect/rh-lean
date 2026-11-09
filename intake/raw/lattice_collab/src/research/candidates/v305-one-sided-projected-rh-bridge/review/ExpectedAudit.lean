import ExpectedSurface

/-! Independent harness inventory only. The fresh frozen V305Audit separately
inventories all constants of the four candidate modules, including private and
generated declarations. These two disjoint inventories collect axioms exactly
once per constant. Reuses the accepted V305 module-ownership procedure. -/

run_cmd do
  let env ← Lean.getEnv
  let modules := env.header.moduleNames
  let moduleOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => modules[idx.toNat]!
    | none => `_current
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for (recordPrefix, ownedModules) in [("V305_REVIEW", #[`ExpectedSurface])] do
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
      for axiomName in axioms do
        unless allowed.contains axiomName do
          Lean.throwError m!"V305_REVIEW_FORBIDDEN_AXIOM declaration={name} axiom={axiomName}"
      let rendered := String.intercalate ", " ((axioms.qsort Lean.Name.lt).toList.map toString)
      Lean.logInfo m!"{recordPrefix}_AXIOMS declaration={name} axioms=[{rendered}]"
    for dependency in used.toList.toArray.qsort Lean.Name.lt do
      Lean.logInfo m!"{recordPrefix}_DIRECT declaration={dependency} module={moduleOf dependency}"
