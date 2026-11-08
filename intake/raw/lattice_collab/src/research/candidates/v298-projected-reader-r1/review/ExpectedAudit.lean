import ExpectedSurface

/-! V298 independent compiled-ownership audit (fresh nonauthor reviewer).

The program enumerates every compiled constant whose defining module is one of
the 14 owned modules. That includes private, auxiliary and generated names
(`_private.*`, `match_*`, `proof_*`, `eq_*` and so on). It does the same,
separately, for the harness module `ExpectedSurface`. For each constant it
emits exactly one transitive `collectAxioms` record, rendered on one line with
`String.intercalate` so that a long axiom list cannot wrap. It fails hard if a
non-allowed axiom appears, including `sorryAx`.

OriginalMellinRH is upstream. Its constants are not enumerated as owned; the
ones actually used enter through the transitive axiom records of the owned
constants, among them the main theorem. -/

run_cmd do
  let env ← Lean.getEnv
  let modules := env.header.moduleNames
  let moduleOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => modules[idx.toNat]!
    | none => `_current
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let candidate : Array Lean.Name := #[
    `ProjectedReader, `ProjectedArithmetic, `ProjectedDescent, `ProjectedArithmeticPrefix,
    `ProjectedVariance, `ProjectedCubicStability, `ProjectedKernel, `ProjectedCombined,
    `ProjectedHolomorphicRH, `ProjectedMultiplierAlgebra, `ProjectedContinuum,
    `ProjectedMellin, `ProjectedMultiplierIntegral, `ProjectedRH]
  for (recordPrefix, ownedModules) in [("V298", candidate), ("V298_REVIEW", #[`ExpectedSurface])] do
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
          Lean.throwError m!"V298_REVIEW_FORBIDDEN_AXIOM declaration={name} axiom={axiomName}"
      let rendered := String.intercalate ", " ((axioms.qsort Lean.Name.lt).toList.map toString)
      Lean.logInfo m!"{recordPrefix}_AXIOMS declaration={name} axioms=[{rendered}]"
    for dependency in used.toList.toArray.qsort Lean.Name.lt do
      Lean.logInfo m!"{recordPrefix}_DIRECT declaration={dependency} module={moduleOf dependency}"
