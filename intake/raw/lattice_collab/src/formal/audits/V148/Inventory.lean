import NegativeComplete
import NegativeRankPairs
import NegativeAxisPairs

-- Enumerate all kernel constants by actual mathematical source module.
-- Cache the module-name array once; rebuilding it for every constant is costly.
-- Inventory/Audit implementation auxiliaries are instrumentation, not mathematics.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modules : List Lean.Name := [`NegativeRankOne, `NegativeRankPairs, `NegativeAxis, `NegativeAxisPairs, `NegativeComplete]
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modules.contains moduleNames[idx.toNat]! then
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    let idx := (env.getModuleIdxFor? name).get!
    let modName := moduleNames[idx.toNat]!
    Lean.logInfo m!"V148_DECL {modName} {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
