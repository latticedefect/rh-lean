import ProjectedCombined
import ProjectedRH

-- Actual definitions and final endpoint types; inventory emits each axiom record once.
#check @DesertTargetAudit.V298.exact_descent
#check @DesertTargetAudit.V298.exact_descent_centered
#check @DesertTargetAudit.V298.G_abs_le
#check @DesertTargetAudit.V298.fullWeighted_abs_le
#check @DesertTargetAudit.V298.combined_abs_le
#check @DesertTargetAudit.V298.cubic_root_re_neg
#check @DesertTargetAudit.V298.MultiplierAlgebra.actual_coefficient_signs
#check @DesertTargetAudit.V298.MultiplierAlgebra.actual_common_mode_eq_zero
#check @DesertTargetAudit.V298.Continuum.actual_reader_error
#check @DesertTargetAudit.V298.Continuum.V_D_mul_M
#check @DesertTargetAudit.V298.Continuum.common_zero
#check @DesertTargetAudit.V298.Continuum.differentiable_M
#check @DesertTargetAudit.V298.Mellin.reader_error_bounded
#check @DesertTargetAudit.V298.Mellin.differentiableOn_productContinuation
#check @DesertTargetAudit.V298.Mellin.productContinuation_eq_LSeries
#check @DesertTargetAudit.V298.riemannHypothesis_of_multiplier_continuations
#check @DesertTargetAudit.V298.riemannHypothesis_of_projectedTwoWidthBound
#print DesertTargetAudit.V298.logMean
#print DesertTargetAudit.V298.ell
#print DesertTargetAudit.V298.variance
#print DesertTargetAudit.V298.b
#print DesertTargetAudit.V298.ktilde
#print DesertTargetAudit.V298.Dtilde
#print DesertTargetAudit.V298.ProjectedTwoWidthBound
#print DesertTargetAudit.V298.B0
#print DesertTargetAudit.V298.M0
#print DesertTargetAudit.V298.J0
#print DesertTargetAudit.V298.C0
#print DesertTargetAudit.V298.h_E
#print DesertTargetAudit.V298.P_E
#print DesertTargetAudit.V298.tail_E
#print DesertTargetAudit.V298.B
#print DesertTargetAudit.V298.M3
#print DesertTargetAudit.V298.g
#print DesertTargetAudit.V298.G
#print DesertTargetAudit.V298.lowerColumn
#print DesertTargetAudit.V298.fullWeighted
#print DesertTargetAudit.V298.Continuum.L
#print DesertTargetAudit.V298.Continuum.A
#print DesertTargetAudit.V298.Continuum.mean
#print DesertTargetAudit.V298.Continuum.V
#print DesertTargetAudit.V298.Continuum.B
#print DesertTargetAudit.V298.Continuum.beta
#print DesertTargetAudit.V298.Continuum.kappa
#print DesertTargetAudit.V298.Continuum.Y
#print DesertTargetAudit.V298.Continuum.M
#print DesertTargetAudit.V298.Continuum.D
#print DesertTargetAudit.V298.Continuum.Apoly
#print DesertTargetAudit.V298.Continuum.Bpoly
#print DesertTargetAudit.V298.Mellin.cutY
#print DesertTargetAudit.V298.Mellin.mellinReader
#print DesertTargetAudit.V298.Mellin.integralMultiplier
#print DesertTargetAudit.V298.Mellin.correction
#print DesertTargetAudit.V298.Mellin.productContinuation
#print DesertTargetAudit.V282.blk
#print DesertTargetAudit.V282.kW
#print DesertTargetAudit.V282.f
#print DesertTargetAudit.V295.h
#print DesertTargetAudit.V295.P
#print DesertTargetAudit.V295.E
#print DesertTargetAudit.V295.Q
#print Generations.zetaReg
#print Generations.zetaSing
#print RiemannHypothesis

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name := #[
    `ProjectedReader,
    `ProjectedArithmetic,
    `ProjectedDescent,
    `ProjectedArithmeticPrefix,
    `ProjectedVariance,
    `ProjectedCubicStability,
    `ProjectedKernel,
    `ProjectedCombined,
    `ProjectedHolomorphicRH,
    `ProjectedMultiplierAlgebra,
    `ProjectedContinuum,
    `ProjectedMellin,
    `ProjectedMultiplierIntegral,
    `ProjectedRH]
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
    Lean.logInfo m!"V298_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V298_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    let ax := String.intercalate ", " ((axioms.qsort Lean.Name.lt).toList.map toString)
    Lean.logInfo m!"V298_AXIOMS declaration={name} axioms=[{ax}]"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V298_DIRECT declaration={u} module={modOf u}"
