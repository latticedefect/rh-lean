import ProductBlindness

-- Every constant defined by this unit, including generated/private names.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! ∈ #[`ProductBlindness] then
        Lean.logInfo m!"V228_MODULE {name} {moduleNames[idx.toNat]!}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V228_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

-- Exact elaborated statements of the owned definitions, endpoints and suppliers used.
#print DesertOctavian.V228.polar
#print DesertOctavian.V228.e0
#print DesertOctavian.V228.polarC
#print DesertOctavian.V228.oneC
#print DesertOctavian.V228.rng
#print DesertOctavian.V228.candidates
#print DesertOctavian.V228.unitList
#check @DesertOctavian.V228.carry_blindness
#check @DesertOctavian.V228.carry_blindness_left
#check @DesertOctavian.V228.carry_blindness_right
#check @DesertOctavian.V228.polar_star_adjoint
#check @DesertOctavian.V228.polar_star_left_both
#check @DesertOctavian.V228.polar_star_right_both
#check @DesertOctavian.V228.star_star_octConj_right
#check @DesertOctavian.V228.unitList_length
#check @DesertOctavian.V228.unitList_nodup
#check @DesertOctavian.V228.candidates_filter
#check @DesertOctavian.V228.mem_candidates
#check @DesertOctavian.V228.mem_unitList_iff
#check @DesertOctavian.V228.starZ_latticeVec
#check @DesertOctavian.V228.latticeN_latticeProduct
#check @DesertOctavian.V228.polar_phys
#check @DesertOctavian.V228.octConj_phys
#check @DesertOctavian.V228.unit_left_perm
#check @DesertOctavian.V228.unit_right_perm
#check @DesertOctavian.V228.unit_conj_perm
#check @DesertOctavian.V228.sum_polar_oneC
#check @DesertOctavian.V228.sum_polar_row
#check @DesertOctavian.V228.degree8_pair_sum
#check @DesertOctavian.V228.degree8_certificate
#check @DesertOctavian.V228.degree8_certificate_phys
#check @DesertOctavian.V228.shell_one_eq
#check @DesertOctavian.V228.shell_one_card
#check @DesertOctavian.V228.degree8_certificate_shell
#check @DesertOctavian.latticeProduct
#check @DesertOctavian.physical_latticeProduct
#check @DesertOctavian.V133.weightedInner_star
#check @DesertOctavian.star_octConj_left
#check @DesertOctavian.normSq_star
#check @DesertOctavian.latticeN_eval
#check @DesertOctavian.latticeVec_conj
#check @DesertOctavian.mem_shell
