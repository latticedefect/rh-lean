import PairExcess
import PairExcessBridge

-- Every constant defined by this unit's modules, including generated/private names.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let m := moduleNames[idx.toNat]!
      if m == `PairExcess || m == `PairExcessBridge then
        Lean.logInfo m!"V247_MODULE {name} {m}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V247_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
