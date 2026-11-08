import WindowWall

-- Every constant defined by this unit, including generated/private names.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! ∈ #[`WindowWall] then
        Lean.logInfo m!"V213_MODULE {name} {moduleNames[idx.toNat]!}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V213_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

-- Exact elaborated statements of the two endpoints and the suppliers they use.
#check @DesertOctavian.V213.actual_mixedGate_window_equivalence
#check @DesertOctavian.V213.actual_mixedGate_window_two_way
#check @DesertOctavian.V176.mixedGate_arithmetic_remainder_bound
#check @DesertOctavian.V199.actual_offProfileGate_uniform_polylog_decay
#check @DesertOctavian.V201.actual_c_id_neg
