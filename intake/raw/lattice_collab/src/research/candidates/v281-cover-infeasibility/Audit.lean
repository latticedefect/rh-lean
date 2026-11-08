import CoverInfeasibility

-- Every constant defined by the unit's modules CoverData and CoverInfeasibility, including
-- generated/private names, with its transitive axioms (collectAxioms follows every dependency
-- through Mathlib). Exactly one collectAxioms report per constant.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let m := moduleNames[idx.toNat]!
      if m == `CoverInfeasibility || m == `CoverData then
        Lean.logInfo m!"V281_MODULE {name} {m}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V281_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

-- The direct (one-step) external dependencies of the two modules: every constant referenced by
-- the type or value of a constant defined there and not itself defined there.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let owned := fun (m : Lean.Name) => m == `CoverInfeasibility || m == `CoverData
  let mut used : Lean.NameSet := {}
  for (name, ci) in env.constants.toList do
    if owned (modOf name) then
      for u in ci.getUsedConstantsAsSet.toList do
        if !owned (modOf u) then
          used := used.insert u
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V281_DIRECT {u} {modOf u}"
