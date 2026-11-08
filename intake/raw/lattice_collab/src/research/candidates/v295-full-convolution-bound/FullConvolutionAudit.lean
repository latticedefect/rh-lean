import FullConvolutionBound

-- Literal intended objects and endpoints; no duplicate endpoint axiom commands.
#check @DesertTargetAudit.V295.full_convolution_identity
#check @DesertTargetAudit.V295.exact_descent
#check @DesertTargetAudit.V295.fullWeighted_abs_le
#check @DesertTargetAudit.V295.combined_reader_abs_le
#check @DesertTargetAudit.V295.compensated_combined_reader_abs_le
#print DesertTargetAudit.V295.zetaAF
#print DesertTargetAudit.V295.muAF
#print DesertTargetAudit.V295.Z3
#print DesertTargetAudit.V295.K
#print DesertTargetAudit.V295.lambda
#print DesertTargetAudit.V295.u
#print DesertTargetAudit.V295.P
#print DesertTargetAudit.V295.F
#print DesertTargetAudit.V295.inverseCoeff
#print DesertTargetAudit.V295.c
#print DesertTargetAudit.V295.c_E
#print DesertTargetAudit.V295.F_E
#print DesertTargetAudit.V295.G_E
#print DesertTargetAudit.V295.E
#print DesertTargetAudit.V295.Q
#print DesertTargetAudit.V295.lowerColumn
#print DesertTargetAudit.V295.fullWeighted
#print DesertTargetAudit.V295.D
#print DesertTargetAudit.V295.Lr
#print DesertTargetAudit.V282.blk
#print DesertTargetAudit.V282.kW
#print DesertTargetAudit.V282.deltaW

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name := #[
    `FullConvolutionArithmetic, `FullConvolutionProduct, `FullConvolutionInverse,
    `FullConvolutionSupport, `FullConvolutionDescent, `FullConvolutionNormalization,
    `FullConvolutionRenewal, `FullConvolutionRenewalBound, `FullConvolutionConstants,
    `FullConvolutionMean, `FullConvolutionPrefixes, `FullConvolutionLog,
    `FullConvolutionAbel, `FullConvolutionKernel, `FullConvolutionBound]
  let isOwned := fun (n : Lean.Name) => ownedModules.contains (modOf n)
  let mut names : Array Lean.Name := #[]
  let mut used : Lean.NameSet := {}
  for (name, ci) in env.constants.toList do
    if isOwned name then
      names := names.push name
      for u in ci.getUsedConstantsAsSet.toList do
        if !isOwned u then
          used := used.insert u
  for modName in ownedModules do
    let count := (names.filter fun n => modOf n == modName).size
    Lean.logInfo m!"V295_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V295_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    let ax := String.intercalate ", " ((axioms.qsort Lean.Name.lt).toList.map toString)
    Lean.logInfo m!"V295_AXIOMS declaration={name} axioms=[{ax}]"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V295_DIRECT declaration={u} module={modOf u}"
