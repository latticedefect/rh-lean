import EndpointBounds

/-! Development audit of the exact two owned mathematical modules. -/

#check @DesertTargetAudit.V291.endpointCoeff
#check @DesertTargetAudit.V291.windowN
#check @DesertTargetAudit.V291.lowerPrimes
#check @DesertTargetAudit.V291.primeDeficit
#check @DesertTargetAudit.V291.endpointCoeff_eq_zero_of_not_mem
#check @DesertTargetAudit.V291.endpointCoeff_nonneg
#check @DesertTargetAudit.V291.endpointMass_eq_sum_endpointCoeff
#check @DesertTargetAudit.V291.multiples_interval_card_lower
#check @DesertTargetAudit.V291.composite_minFac_scale
#check @DesertTargetAudit.V291.quarter_multiples_card_lower
#check @DesertTargetAudit.V291.windowN_add_one
#check @DesertTargetAudit.V291.two_le_windowN
#check @DesertTargetAudit.V291.windowN_bound_of_lt
#check @DesertTargetAudit.V291.upper_block_mem_row
#check @DesertTargetAudit.V291.twice_lower_mem_upper
#check @DesertTargetAudit.V291.lower_prime_gt_two
#check @DesertTargetAudit.V291.divisors_two_mul_prime
#check @DesertTargetAudit.V291.box_one_eq_zero
#check @DesertTargetAudit.V291.twice_prime_row
#check @DesertTargetAudit.V291.joint_deficit_eq_twice_sum
#check @DesertTargetAudit.V291.remote_sqrt_gap_lower
#check @DesertTargetAudit.V291.remote_weight_lower
#check @DesertTargetAudit.V291.endpointCoeff_composite_lower
#check @DesertTargetAudit.V291.endpointCoeff_composite_uniform
#check @DesertTargetAudit.V291.endpointCoeff_mono_of_block_subset
#check @DesertTargetAudit.V291.endpointCoeff_composite_four
#check @DesertTargetAudit.V291.twice_prime_not_prime
#check @DesertTargetAudit.V291.minFac_twice_prime
#check @DesertTargetAudit.V291.endpointCoeff_twice_lower_prime
#check @DesertTargetAudit.V291.joint_deficit_le_endpointMass
#check @DesertTargetAudit.V291.localizationR_two_scaled
#check @DesertTargetAudit.V291.joint_deficit_le_localization
#print DesertTargetAudit.V291.endpointCoeff
#print DesertTargetAudit.V291.windowN
#print DesertTargetAudit.V291.lowerPrimes
#print DesertTargetAudit.V291.primeDeficit
#check @DesertTargetAudit.V287.blk
#print DesertTargetAudit.V287.blk
#check @DesertTargetAudit.V287.mem_blk
#print DesertTargetAudit.V287.mem_blk
#check @DesertTargetAudit.V288.edgeSet
#print DesertTargetAudit.V288.edgeSet
#check @DesertTargetAudit.V288.pairWeight
#print DesertTargetAudit.V288.pairWeight
#check @DesertTargetAudit.V288.endpointMass
#print DesertTargetAudit.V288.endpointMass
#check @DesertTargetAudit.V288.localizationR
#print DesertTargetAudit.V288.localizationR
#check @DesertTargetAudit.V288.endpointMass_vonMangoldt_le
#print DesertTargetAudit.V288.endpointMass_vonMangoldt_le

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let m := moduleNames[idx.toNat]!
      if (m == `EndpointCoeffDeficit || m == `EndpointBounds) then
        Lean.logInfo m!"V291_MODULE {name} {m}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V291_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let mut used : Lean.NameSet := {}
  for (name, ci) in env.constants.toList do
    if (modOf name == `EndpointCoeffDeficit || modOf name == `EndpointBounds) then
      for u in ci.getUsedConstantsAsSet.toList do
        if (modOf u != `EndpointCoeffDeficit && modOf u != `EndpointBounds) then
          used := used.insert u
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V291_DIRECT {u} {modOf u}"
