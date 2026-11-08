import WindowRigidity

-- Every constant defined by the unit's module WindowRigidity, including generated/private
-- names, with its transitive axioms (collectAxioms follows every dependency through
-- Mathlib). Exactly one collectAxioms report per constant; the endpoints listed in
-- check.py are among these constants.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let m := moduleNames[idx.toNat]!
      if m == `WindowRigidity then
        Lean.logInfo m!"V271_MODULE {name} {m}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V271_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

-- The direct (one-step) external dependencies of WindowRigidity: every constant referenced
-- by the type or value of a constant defined there and not itself defined there.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let mut used : Lean.NameSet := {}
  for (name, ci) in env.constants.toList do
    if modOf name == `WindowRigidity then
      for u in ci.getUsedConstantsAsSet.toList do
        if modOf u != `WindowRigidity then
          used := used.insert u
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V271_DIRECT {u} {modOf u}"
