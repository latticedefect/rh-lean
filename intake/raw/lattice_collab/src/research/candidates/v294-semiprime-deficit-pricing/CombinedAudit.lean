import SymmetricPricing

#check @DesertTargetAudit.V294.graphDeficit_le_endpointMass
#check @DesertTargetAudit.V294.graphDeficit_le_graphBudget
#check @DesertTargetAudit.V294.signed_lowPrime_pricing
#check @DesertTargetAudit.V294.symmetricDeficit_le_endpointMass
#check @DesertTargetAudit.V294.symmetricDeficit_le_graphBudget
#check @DesertTargetAudit.V294.signed_symmetric_pricing
#check @DesertTargetAudit.V294.prime_square_row
#check @DesertTargetAudit.V294.prime_pair_deficit_le_row
#check @DesertTargetAudit.V294.symmetric_product_fiber_card_le_two
#print DesertTargetAudit.V294.smallPrimes
#print DesertTargetAudit.V294.partners
#print DesertTargetAudit.V294.deficit
#print DesertTargetAudit.V294.graphDeficit
#print DesertTargetAudit.V294.graphBudget
#print DesertTargetAudit.V294.symmetricDeficit

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let isOwned := fun (n : Lean.Name) =>
    modOf n == `SemiprimePricing || modOf n == `SymmetricPricing
  let mut names : Array Lean.Name := #[]
  let mut used : Lean.NameSet := {}
  for (name, ci) in env.constants.toList do
    if isOwned name then
      names := names.push name
      for u in ci.getUsedConstantsAsSet.toList do
        if !isOwned u then
          used := used.insert u
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V294_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    Lean.logInfo m!"V294_AXIOMS declaration={name} axioms={axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V294_DIRECT declaration={u} module={modOf u}"
