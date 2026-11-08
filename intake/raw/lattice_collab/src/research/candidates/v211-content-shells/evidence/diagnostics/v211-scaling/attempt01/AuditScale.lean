import ContentScale

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! == `ContentScale then
        Lean.logInfo m!"V211_SCALE_MODULE {name} {moduleNames[idx.toNat]!}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V211_SCALE_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

#print DesertOctavian.V211.latticeVec_zsmul
#print DesertOctavian.V211.physical_lattice_zsmul
#print DesertOctavian.V211.latticeN_zsmul
#print DesertOctavian.V211.actual_shellMap_of_pos_proportional
#print axioms DesertOctavian.latticeN_eval
#print axioms DesertOctavian.normSq_smul
#print axioms DesertOctavian.leftRotate_pos_smul
#print axioms DesertOctavian.V158.shellMap_physical
#print DesertOctavian.latticeVec
#print DesertOctavian.physicalVec
#print DesertOctavian.latticeN
#print DesertOctavian.V158.shellMap
