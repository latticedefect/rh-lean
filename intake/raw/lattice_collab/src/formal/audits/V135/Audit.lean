import Arithmetic

-- Every authored public declaration.
#print axioms DesertOctavian.V135.InOriginalLattice
#print axioms DesertOctavian.V135.quaternion_lattice_iff
#print axioms DesertOctavian.V135.inFactor
#print axioms DesertOctavian.V135.outFactor
#print axioms DesertOctavian.V135.star_quaternion
#print axioms DesertOctavian.V135.conj_quaternion
#print axioms DesertOctavian.V135.swap_numerator
#print axioms DesertOctavian.V135.forced_output_swap
#print axioms DesertOctavian.V135.input_plane
#print axioms DesertOctavian.V135.represented_iff_inFactor
#print axioms DesertOctavian.V135.inFactor_norm
#print axioms DesertOctavian.V135.swap_operator
#print axioms DesertOctavian.V135.swap_norm
#print axioms DesertOctavian.V135.swap_profile
#print axioms DesertOctavian.V135.IsInteger
#print axioms DesertOctavian.V135.integer_neg_iff
#print axioms DesertOctavian.V135.integer_mul
#print axioms DesertOctavian.V135.integer_of_coprime_products
#print axioms DesertOctavian.V135.primitive_circle_coprime
#print axioms DesertOctavian.V135.returnMesh
#print axioms DesertOctavian.V135.integer_denominator_iff
#print axioms DesertOctavian.V135.primitive_pair_lattice_iff
#print axioms DesertOctavian.V135.returnMesh_integer
#print axioms DesertOctavian.V135.rational_circle_unit
#print axioms DesertOctavian.V135.mesh_pair_norm
#print axioms DesertOctavian.V135.primitive_return_shell_even
#print axioms DesertOctavian.V135.primitive_return_no_odd_shell

-- Every private finite calculation and assembly helper.
-- Lean's #print axioms uses this same collector. Numeric name components
-- require Name.num; reject any missing constant before collecting axioms.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.Swap 0) `DesertOctavian.V135.swap_0,
    Lean.Name.append (Lean.Name.num `_private.Swap 0) `DesertOctavian.V135.swap_1,
    Lean.Name.append (Lean.Name.num `_private.Swap 0) `DesertOctavian.V135.swap_2,
    Lean.Name.append (Lean.Name.num `_private.Swap 0) `DesertOctavian.V135.swap_3,
    Lean.Name.append (Lean.Name.num `_private.Swap 0) `DesertOctavian.V135.swap_4,
    Lean.Name.append (Lean.Name.num `_private.Swap 0) `DesertOctavian.V135.swap_5,
    Lean.Name.append (Lean.Name.num `_private.Swap 0) `DesertOctavian.V135.swap_6,
    Lean.Name.append (Lean.Name.num `_private.Swap 0) `DesertOctavian.V135.swap_7]
  for constName in names do
    unless (← Lean.getEnv).contains constName do
      throwError "Missing private audit declaration: {constName}"
    let axioms ← Lean.collectAxioms constName
    if axioms.isEmpty then
      Lean.logInfo m!"'{constName}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{constName}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

-- Actual-object upstream suppliers and original multiplication bridges.
#print axioms DesertOctavian.physicalVec
#print axioms DesertOctavian.physicalVec_norm_shell
#print axioms DesertOctavian.latticeVec
#print axioms DesertOctavian.latticeVec_apply
#print axioms DesertOctavian.mem_shell
#print axioms DesertOctavian.fourSquareCoefficients
#print axioms DesertOctavian.fourSquareLift_lattice
#print axioms DesertOctavian.castZ
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.normSq_pos
#print axioms DesertOctavian.normSq_octConj
#print axioms DesertOctavian.V134.quaternion
#print axioms DesertOctavian.V134.normalizedOuter
#print axioms DesertOctavian.V134.normalizedOuter_apply
#print axioms DesertOctavian.V134.normalizedOuter_norm
#print axioms DesertOctavian.V134.represented_input_iff_plane
#print axioms DesertOctavian.V134.normalized_twist_profile
#print axioms DesertOctavian.V134.normSq_quaternion
#print axioms Generations.octB
#print axioms Int.gcd_eq_gcd_ab
#print axioms Int.gcd_dvd_left
#print axioms Int.gcd_dvd_right
#print axioms Int.gcd_pos_of_ne_zero_left
#print axioms Int.isCoprime_iff_gcd_eq_one
#print axioms PythagoreanTriple.even_odd_of_coprime
