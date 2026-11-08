import EndpointMass

/-! Uncompiled audit draft. One transitive-axiom record per owned constant,
including every generated/private constant belonging to EndpointMass. -/

#check @DesertTargetAudit.V288.edgeSet
#check @DesertTargetAudit.V288.pairWeight
#check @DesertTargetAudit.V288.endpointMass
#check @DesertTargetAudit.V288.twistedLoad
#check @DesertTargetAudit.V288.localizationR
#check @DesertTargetAudit.V288.charge_eq_vonMangoldt_of_gcd
#check @DesertTargetAudit.V288.endpoint_term_le
#check @DesertTargetAudit.V288.endpointMass_vonMangoldt_le
#check @DesertTargetAudit.V288.twistedLoad_le_endpointMass

#print DesertTargetAudit.V288.edgeSet
#print DesertTargetAudit.V288.pairWeight
#print DesertTargetAudit.V288.endpointMass
#print DesertTargetAudit.V288.twistedLoad
#print DesertTargetAudit.V288.localizationR

-- Imported public suppliers: check their actual compiled types as well.
#check @DesertTargetAudit.V287.blk
#check @DesertTargetAudit.V287.mem_blk
#check @DesertTargetAudit.V287.charge
#check @DesertTargetAudit.V287.charge_nonneg
#check @DesertTargetAudit.V287.minFac_dvd_of_gcd
#check @DesertTargetAudit.V287.vonMangoldt_eq_zero
#check @DesertTargetAudit.V287.weight_le
#check @DesertTargetAudit.V287.pair_sum_le
#check @DesertTargetAudit.V287.product_sum_eq
#check @DesertTargetAudit.V287.card_dvd_le
#check @DesertTargetAudit.V287.sum_div_minFac_le
#check @DesertTargetAudit.V287.sum_vonMangoldt_le
#check @DesertTargetAudit.V287.final_algebra
#check @DesertTargetAudit.V287.blk.eq_1

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let m := moduleNames[idx.toNat]!
      if m == `EndpointMass then
        Lean.logInfo m!"V288_MODULE {name} {m}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V288_DECL {name}"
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
    if modOf name == `EndpointMass then
      for u in ci.getUsedConstantsAsSet.toList do
        if modOf u != `EndpointMass then
          used := used.insert u
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V288_DIRECT {u} {modOf u}"
