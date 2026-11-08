import TauThreeDigits

-- Every constant defined by this unit, including generated/private names.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! ∈ #[`TauThreeDigits] then
        Lean.logInfo m!"V231_MODULE {name} {moduleNames[idx.toNat]!}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V231_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

-- Exact elaborated statements of the owned definitions, endpoints and suppliers used.
#print DesertOctavian.V231.assoc
#print DesertOctavian.V231.mmul
#print DesertOctavian.V231.A
#print DesertOctavian.V231.Phi
#print DesertOctavian.V231.assocC
#check @DesertOctavian.V231.e0_eq_v224
#check @DesertOctavian.V231.Phi_of
#check @DesertOctavian.V231.star_anticomm
#check @DesertOctavian.V231.assoc_re
#check @DesertOctavian.V231.assoc_self_left
#check @DesertOctavian.V231.assoc_self_right
#check @DesertOctavian.V231.assoc_flexible
#check @DesertOctavian.V231.assoc_cyclic
#check @DesertOctavian.V231.assoc_swap12
#check @DesertOctavian.V231.assoc_swap23
#check @DesertOctavian.V231.assoc_swap13
#check @DesertOctavian.V231.octConj_assoc
#check @DesertOctavian.V231.assoc_mul_left_right
#check @DesertOctavian.V231.assoc_mul_right_right
#check @DesertOctavian.V231.assoc_mul_first_last
#check @DesertOctavian.V231.assoc_mul_first_mid
#check @DesertOctavian.V231.assoc_mul_first_mid'
#check @DesertOctavian.V231.polar_star_linearized
#check @DesertOctavian.V231.polar_assoc_swap
#check @DesertOctavian.V231.polar_assoc_first
#check @DesertOctavian.V231.polar_assoc_second
#check @DesertOctavian.V231.polar_assoc_third
#check @DesertOctavian.V231.polar_assoc_bc
#check @DesertOctavian.V231.polar_assoc_ab
#check @DesertOctavian.V231.polar_assoc_ac
#check @DesertOctavian.V231.polar_assoc_right_product
#check @DesertOctavian.V231.polar_assoc_left_product
#check @DesertOctavian.V231.polar_assoc_bac
#check @DesertOctavian.V231.polar_assoc_acb
#check @DesertOctavian.V231.mmul_digits
#check @DesertOctavian.V231.mmul_right_eq
#check @DesertOctavian.V231.mmul_left_eq
#check @DesertOctavian.V231.mmul_bracket_sub
#check @DesertOctavian.V231.term_a_zero
#check @DesertOctavian.V231.term_c_zero
#check @DesertOctavian.V231.carry_vector_right
#check @DesertOctavian.V231.carry_vector_left
#check @DesertOctavian.V231.term_main_right
#check @DesertOctavian.V231.term_main_left
#check @DesertOctavian.V231.phi_right_terms
#check @DesertOctavian.V231.phi_left_terms
#check @DesertOctavian.V231.phi_right_orient
#check @DesertOctavian.V231.phi_left_orient
#check @DesertOctavian.V231.tau_three_digits
#check @DesertOctavian.V231.tau_other_bracket
#check @DesertOctavian.V231.phi_bracket_neg
#check @DesertOctavian.V231.carry_zero_of_assoc_zero
#check @DesertOctavian.V231.carry_zero_controls
#check @DesertOctavian.V231.tau_three_digits_nonneg
#check @DesertOctavian.V231.tau_three_digits_eq_zero_iff
#check @DesertOctavian.V231.tau_other_bracket_nonneg
#check @DesertOctavian.V231.tau_other_bracket_eq_zero_iff
#check @DesertOctavian.V231.assoc_phys
#check @DesertOctavian.V231.latticeN_eq_zero_iff
#check @DesertOctavian.V231.tau_three_digits_octavian
#check @DesertOctavian.V231.tau_other_bracket_octavian
#check @DesertOctavian.V231.tau_octavian_integer_nonneg
#check @DesertOctavian.V231.tau_octavian_integer_eq_zero_iff
#print DesertOctavian.V228.polar
#print DesertOctavian.V228.e0
#print DesertOctavian.V224.e0
#check @DesertOctavian.V228.polar_eq_two_weightedInner
#check @DesertOctavian.V228.polar_star_adjoint
#check @DesertOctavian.V228.polar_star_left_both
#check @DesertOctavian.V228.polar_star_right_both
#check @DesertOctavian.V228.star_star_octConj_right
#check @DesertOctavian.V228.star_add_left
#check @DesertOctavian.V228.star_e0_left
#check @DesertOctavian.V228.star_e0_right
#check @DesertOctavian.V228.phys_injective
#check @DesertOctavian.V224.star_quadratic
#check @DesertOctavian.star
#check @DesertOctavian.normSq
#check @DesertOctavian.octConj
#check @DesertOctavian.normSq_star
#check @DesertOctavian.star_octConj_left
#check @DesertOctavian.star_octConj_right
#check @DesertOctavian.normSq_nonneg
#check @DesertOctavian.normSq_eq_zero_iff
#check @DesertOctavian.latticeProduct
#check @DesertOctavian.physical_latticeProduct
#check @DesertOctavian.latticeN_eval
#check @DesertOctavian.latticeVec
#check @DesertOctavian.physicalVec
#check @DesertOctavian.latticeN
#check @DesertOctavian.V133.weightedInner_star
