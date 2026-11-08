import CarryBound

-- Every constant defined by this unit, including generated/private names.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! ∈ #[`CarryBound] then
        Lean.logInfo m!"V232_MODULE {name} {moduleNames[idx.toNat]!}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V232_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

-- Exact elaborated statements of the owned definitions, endpoints and suppliers used.
#print DesertOctavian.V232.idM
#print DesertOctavian.V232.PR
#print DesertOctavian.V232.PL
#print DesertOctavian.V232.tau
#print DesertOctavian.V232.Zvec
#print DesertOctavian.V232.DeltaL
#print DesertOctavian.V232.DeltaR
#print DesertOctavian.V232.ct
#print DesertOctavian.V232.J
#print DesertOctavian.V232.phys
#print DesertOctavian.V232.physM
#print DesertOctavian.V232.mmulC
#print DesertOctavian.V232.AC
#print DesertOctavian.V232.idC
#print DesertOctavian.V232.PRC
#print DesertOctavian.V232.tauC
#print DesertOctavian.V232.lp8
#print DesertOctavian.V232.mmulC8
#print DesertOctavian.V232.d114a
#print DesertOctavian.V232.d114b
#print DesertOctavian.V232.d114c
#print DesertOctavian.V232.d114d
#print DesertOctavian.V232.w114C
#print DesertOctavian.V232.w114
#print DesertOctavian.V232.S114
#print DesertOctavian.V232.d64a
#print DesertOctavian.V232.d64b
#print DesertOctavian.V232.d64c
#print DesertOctavian.V232.d64d
#print DesertOctavian.V232.w64C
#print DesertOctavian.V232.w64
#print DesertOctavian.V232.octInv
#print DesertOctavian.V232.gaussChain
#print DesertOctavian.V232.node
#print DesertOctavian.V232.lam114
#print DesertOctavian.V232.W114_1
#print DesertOctavian.V232.W114_2
#print DesertOctavian.V232.W114_3
#print DesertOctavian.V232.x0_114
#print DesertOctavian.V232.nodes114
#check @DesertOctavian.V232.PR_singleton
#check @DesertOctavian.V232.PR_cons
#check @DesertOctavian.V232.PR_three
#check @DesertOctavian.V232.tau_PR_three
#check @DesertOctavian.V232.PL_singleton
#check @DesertOctavian.V232.PL_append_singleton
#check @DesertOctavian.V232.PL_three
#check @DesertOctavian.V232.tau_PL_three
#check @DesertOctavian.V232.tau_eq_DeltaL_sub_DeltaR
#check @DesertOctavian.V232.DeltaR_alt
#check @DesertOctavian.V232.DeltaR_step_core
#check @DesertOctavian.V232.DeltaR_mmul_A
#check @DesertOctavian.V232.DeltaR_A
#check @DesertOctavian.V232.DeltaR_PR
#check @DesertOctavian.V232.DeltaL_PR
#check @DesertOctavian.V232.schur
#check @DesertOctavian.V232.one_add_tau_PR
#check @DesertOctavian.V232.tau_PR_ge_neg_one
#check @DesertOctavian.V232.tau_PR_eq_neg_one_iff
#check @DesertOctavian.V232.ct_mmul
#check @DesertOctavian.V232.ct_A
#check @DesertOctavian.V232.ct_idM
#check @DesertOctavian.V232.J_append_singleton
#check @DesertOctavian.V232.PL_eq_ct_PR_J
#check @DesertOctavian.V232.PL_00
#check @DesertOctavian.V232.normSq_PL_00
#check @DesertOctavian.V232.tau_ct
#check @DesertOctavian.V232.tau_PL
#check @DesertOctavian.V232.tau_PL_le_one
#check @DesertOctavian.V232.tau_PL_eq_one_iff
#check @DesertOctavian.V232.PR_map
#check @DesertOctavian.V232.tau_physM
#check @DesertOctavian.V232.tau_octavian
#check @DesertOctavian.V232.tauC_ge_neg_one
#check @DesertOctavian.V232.tauC_eq_neg_one_iff
#check @DesertOctavian.V232.latticeProduct_eq_lp8
#check @DesertOctavian.V232.PRC_w114
#check @DesertOctavian.V232.PR_w114
#check @DesertOctavian.V232.tauC_S114
#check @DesertOctavian.V232.tau_w114
#check @DesertOctavian.V232.normSq_al_w114
#check @DesertOctavian.V232.al_w114_ne_zero
#check @DesertOctavian.V232.Zvec_w114
#check @DesertOctavian.V232.DeltaL_w114
#check @DesertOctavian.V232.DeltaR_w114
#check @DesertOctavian.V232.carry_bound_sharp
#check @DesertOctavian.V232.PRC_w64
#check @DesertOctavian.V232.tau_w64
#check @DesertOctavian.V232.chain_step
#check @DesertOctavian.V232.node_strict
#check @DesertOctavian.V232.root114_0
#check @DesertOctavian.V232.root114_1
#check @DesertOctavian.V232.root114_2
#check @DesertOctavian.V232.root114_3
#check @DesertOctavian.V232.gaussChain_w114
#check @DesertOctavian.V232.w114_strict_root_witness
#check @DesertOctavian.V232.x0_w114
#print DesertOctavian.V231.assoc
#print DesertOctavian.V231.mmul
#print DesertOctavian.V231.A
#print DesertOctavian.V231.Phi
#print DesertOctavian.V231.assocC
#print DesertOctavian.V228.polar
#print DesertOctavian.V228.e0
#print DesertOctavian.V228.polarC
#print DesertOctavian.V228.oneC
#check @DesertOctavian.V231.tau_three_digits
#check @DesertOctavian.V231.tau_other_bracket
#check @DesertOctavian.V231.assoc_re
#check @DesertOctavian.V231.assoc_cyclic
#check @DesertOctavian.V231.octConj_assoc
#check @DesertOctavian.V231.octConj_star
#check @DesertOctavian.V231.assoc_phys
#check @DesertOctavian.V228.polar_star_adjoint
#check @DesertOctavian.V228.polar_phys
#check @DesertOctavian.V228.phys_oneC
#check @DesertOctavian.V228.octConj_phys
#check @DesertOctavian.V228.phys_injective
#check @DesertOctavian.V228.unitList
#check @DesertOctavian.V228.mem_unitList_iff
#check @DesertOctavian.star
#check @DesertOctavian.normSq
#check @DesertOctavian.octConj
#check @DesertOctavian.normSq_star
#check @DesertOctavian.star_octConj_right
#check @DesertOctavian.normSq_nonneg
#check @DesertOctavian.normSq_eq_zero_iff
#check @DesertOctavian.normSq_pos
#check @DesertOctavian.latticeProduct
#check @DesertOctavian.physical_latticeProduct
#check @DesertOctavian.latticeN_eval
#check @DesertOctavian.latticeVec
#check @DesertOctavian.physicalVec
#check @DesertOctavian.latticeN
#check @DesertOctavian.conjCoefficients
#check @Generations.octC
