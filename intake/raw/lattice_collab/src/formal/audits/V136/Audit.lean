import Orientation

-- Every authored public declaration.
#print axioms DesertOctavian.V136.numeratorK
#print axioms DesertOctavian.V136.numeratorH
#print axioms DesertOctavian.V136.returnContent
#print axioms DesertOctavian.V136.integer_gcd_iff
#print axioms DesertOctavian.V136.integer_gcd_four_iff
#print axioms DesertOctavian.V136.full_pair_lattice_iff
#print axioms DesertOctavian.V136.integer_scaled_content_iff
#print axioms DesertOctavian.V136.full_pair_mesh_iff
#print axioms DesertOctavian.V136.balanced_content_zero_iff
#print axioms DesertOctavian.V136.balanced_content_ne_zero
#print axioms DesertOctavian.V136.full_mesh_norm
#print axioms DesertOctavian.V136.tiltContent
#print axioms DesertOctavian.V136.tiltNorm
#print axioms DesertOctavian.V136.adjugate_first
#print axioms DesertOctavian.V136.adjugate_second
#print axioms DesertOctavian.V136.conjugate_H_product
#print axioms DesertOctavian.V136.orientation_threshold
#print axioms DesertOctavian.V136.orientation_threshold_below_square
#print axioms DesertOctavian.V136.primitive_circle_denominator_coprime
#print axioms DesertOctavian.V136.conjugate_threshold_intersection
#print axioms DesertOctavian.V136.primitive_content_dvd_square
#print axioms DesertOctavian.V136.primitive_content_formula
#print axioms DesertOctavian.V136.primitive_conjugate_coprime
#print axioms DesertOctavian.V136.conjugate_norm_gcd
#print axioms DesertOctavian.V136.primitive_conjugate_product
#print axioms DesertOctavian.V136.tiltContent_scale
#print axioms DesertOctavian.V136.tiltNorm_scale
#print axioms DesertOctavian.V136.conjugate_content_gcd
#print axioms DesertOctavian.V136.conjugate_content_product
#print axioms DesertOctavian.V136.returnContent_dvd_iff
#print axioms DesertOctavian.V136.returnContent_threshold
#print axioms DesertOctavian.V136.returnContent_denominator_power

-- Every private finite calculation and assembly helper.
-- Lean's #print axioms uses this same collector. Numeric name components
-- require Name.num; reject any missing constant before collecting axioms.
run_cmd do
  let names : List Lean.Name := [
]
  for constName in names do
    unless (← Lean.getEnv).contains constName do
      throwError "Missing private audit declaration: {constName}"
    let axioms ← Lean.collectAxioms constName
    if axioms.isEmpty then
      Lean.logInfo m!"'{constName}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{constName}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

-- Actual-object upstream suppliers and original multiplication bridges.
#print axioms DesertOctavian.V135.InOriginalLattice
#print axioms DesertOctavian.V135.quaternion_lattice_iff
#print axioms DesertOctavian.V135.inFactor
#print axioms DesertOctavian.V135.outFactor
#print axioms DesertOctavian.V135.inFactor_norm
#print axioms DesertOctavian.V135.swap_norm
#print axioms DesertOctavian.V135.swap_profile
#print axioms DesertOctavian.V135.represented_iff_inFactor
#print axioms DesertOctavian.V135.IsInteger
#print axioms DesertOctavian.V135.integer_mul
#print axioms DesertOctavian.V135.integer_neg_iff
#print axioms DesertOctavian.V135.primitive_circle_coprime
#print axioms DesertOctavian.V134.quaternion
#print axioms DesertOctavian.V134.normSq_quaternion
#print axioms DesertOctavian.physicalVec
#print axioms DesertOctavian.latticeVec
#print axioms DesertOctavian.normSq
#print axioms Int.gcd_eq_gcd_ab
#print axioms Int.gcd_dvd_left
#print axioms Int.gcd_dvd_right
#print axioms Int.isCoprime_iff_gcd_eq_one
#print axioms Int.exists_gcd_one
#print axioms Int.gcd_mul_right
#print axioms Int.dvd_gcd_iff
#print axioms IsCoprime.dvd_of_dvd_mul_left
#print axioms IsCoprime.mul_dvd
#print axioms IsCoprime.pow_left
#print axioms IsCoprime.pow_right
#print axioms gcd_mul_dvd_mul_gcd
