import DeterminantTransfer

#check @DesertTargetAudit.V291.primeObjective_distance
#check @DesertTargetAudit.V291.full_determinant_distance
#print DesertTargetAudit.V291.primeObjective
#print DesertTargetAudit.V291.compositeObjective

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let mut names : Array Lean.Name := #[]
  let mut used : Lean.NameSet := {}
  for (name, ci) in env.constants.toList do
    if modOf name == `DeterminantTransfer then
      Lean.logInfo m!"V291PF_MODULE {name} {modOf name}"
      names := names.push name
      for u in ci.getUsedConstantsAsSet.toList do
        if modOf u != `DeterminantTransfer then
          used := used.insert u
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V291PF_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V291PF_DIRECT {u} {modOf u}"
