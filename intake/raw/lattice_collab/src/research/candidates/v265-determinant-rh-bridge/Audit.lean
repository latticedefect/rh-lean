import MertensNormalization
import DeterminantRHBridge

-- Every constant defined by the unit's modules MertensNormalization and DeterminantRHBridge,
-- including generated/private names, with its transitive axioms (collectAxioms follows
-- every dependency, through OriginalMellinRH and Mathlib). Exactly one collectAxioms report
-- per constant; the listed endpoints are among these constants (checked by check.py).
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let m := moduleNames[idx.toNat]!
      if m == `MertensNormalization || m == `DeterminantRHBridge then
        Lean.logInfo m!"V265_MODULE {name} {m}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V265_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

-- The direct (one-step) external dependencies of the normalization module: every constant
-- referenced by the type or value of a constant defined in MertensNormalization and not itself
-- defined there, with its defining module.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let mut used : Lean.NameSet := {}
  for (name, ci) in env.constants.toList do
    if modOf name == `MertensNormalization then
      for u in ci.getUsedConstantsAsSet.toList do
        if modOf u != `MertensNormalization then
          used := used.insert u
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V265_NORM_DIRECT {u} {modOf u}"
