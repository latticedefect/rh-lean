import NonnegativeMellinBoundary
import RealZetaNonvanishing
import OneSidedProjectedMellin
import OneSidedProjectedRH

-- DRAFT TEMPLATE: finalize after the complete four-module freeze and source review.
-- No standalone #print axioms: the compiled inventory emits exactly one per constant.
#print DesertTargetAudit.V305.OneSidedProjectedTwoWidthBound
#print DesertTargetAudit.V305.tailMellin
#print DesertTargetAudit.V305.tailFun
#print DesertTargetAudit.V305.compactCutY
#print DesertTargetAudit.V298.Dtilde
#print DesertTargetAudit.V282.f
#print DesertTargetAudit.V282.blk
#print DesertTargetAudit.V298.Continuum.Y
#print DesertTargetAudit.V298.Continuum.kappa
#print DesertTargetAudit.V298.Continuum.M
#print DesertTargetAudit.V298.Mellin.cutY
#print DesertTargetAudit.V298.Mellin.mellinReader
#print DesertTargetAudit.V298.Mellin.correction
#print DesertTargetAudit.V298.Mellin.integralMultiplier
#print DesertTargetAudit.V298.Mellin.productContinuation
#print Generations.zetaReg
#print Generations.zetaSing
#print RiemannHypothesis
#check @DesertTargetAudit.V305.nonnegative_mellin_integrable_of_entire_relation
#check @DesertTargetAudit.V305.differentiableOn_tailMellin_of_integrable
#check @DesertTargetAudit.V305.zetaReg_ne_zero_of_pos_real
#check @DesertTargetAudit.V305.oneSided_Y_bound
#check @DesertTargetAudit.V305.Y_coarse_bound
#check @DesertTargetAudit.V305.mellinConvergent_cutY_initial
#check @DesertTargetAudit.V305.productContinuation_eq_LSeries_of_integrable
#check @DesertTargetAudit.V305.differentiable_compactJ
#check @DesertTargetAudit.V305.compactCutY_add_tail
#check @DesertTargetAudit.V298.Mellin.reader_error_bounded
#check @DesertTargetAudit.V298.Mellin.integral_tsum_dilate_inv
#check @DesertTargetAudit.V298.Mellin.LSeriesSummable_actual
#check @DesertTargetAudit.V298.Mellin.LSeries_actual
#check @DesertTargetAudit.V298.Continuum.common_zero
#check @DesertTargetAudit.V298.riemannHypothesis_of_multiplier_continuations
#check @DesertTargetAudit.V305.riemannHypothesis_of_oneSidedProjectedTwoWidthBound
#check (DesertTargetAudit.V305.riemannHypothesis_of_oneSidedProjectedTwoWidthBound :
  ∀ sigma : ℝ, (sigma = 1 ∨ sigma = -1) →
    DesertTargetAudit.V305.OneSidedProjectedTwoWidthBound sigma → RiemannHypothesis)

#check @DesertTargetAudit.V305.oneSided_entire_relation
#check @DesertTargetAudit.V305.mellinConvergent_cutY_of_oneSided
#check @DesertTargetAudit.V305.differentiableOn_productContinuation_of_oneSided
#print DesertTargetAudit.V305.oneSidedTail
#print DesertTargetAudit.V305.oneSidedP
#print DesertTargetAudit.V305.oneSidedQ

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name := #[
    `NonnegativeMellinBoundary,
    `RealZetaNonvanishing,
    `OneSidedProjectedMellin,
    `OneSidedProjectedRH]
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
    Lean.logInfo m!"V305_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V305_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    let ax := String.intercalate ", " ((axioms.qsort Lean.Name.lt).toList.map toString)
    Lean.logInfo m!"V305_AXIOMS declaration={name} axioms=[{ax}]"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V305_DIRECT declaration={u} module={modOf u}"
