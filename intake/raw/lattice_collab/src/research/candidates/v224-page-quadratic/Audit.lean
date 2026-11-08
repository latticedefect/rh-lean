import PageQuadratic

-- Every constant defined by this unit, including generated/private names.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! ∈ #[`PageQuadratic] then
        Lean.logInfo m!"V224_MODULE {name} {moduleNames[idx.toNat]!}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V224_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

-- Exact elaborated statements of the owned definitions, endpoints and suppliers used.
#print DesertOctavian.V224.e0
#print DesertOctavian.V224.imPart
#print DesertOctavian.V224.unitCoeff
#check @DesertOctavian.V224.star_quadratic
#check @DesertOctavian.V224.normSq_re_im
#check @DesertOctavian.V224.physicalVec_latticeVec_trace
#check @DesertOctavian.V224.physicalVec_latticeVec_star_self
#check @DesertOctavian.V224.physicalVec_latticeVec_four_normSq_imPart
#check @DesertOctavian.V224.latticeN_trace_sq_le
#check @DesertOctavian.V224.latticeN_trace_sq_eq_iff_imPart
#check @DesertOctavian.V224.latticeN_trace_sq_eq_iff_scalar
#check @DesertOctavian.V224.latticeN_trace_sq_eq_iff_coeff
#check @DesertOctavian.V224.octB_col_zero
#check @DesertOctavian.V224.trace_sq_eq_coeff_single_counterexamples
#check @DesertOctavian.V224.actual_octavian_page_quadratic
#check @DesertOctavian.latticeN_eval
#check @DesertOctavian.normSq_nonneg
#check @DesertOctavian.normSq_eq_zero_iff
