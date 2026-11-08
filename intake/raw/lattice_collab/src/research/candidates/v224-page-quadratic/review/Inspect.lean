import PageQuadratic

-- Reviewer inspection (V224 review-01): original objects the endpoints mention,
-- and standard #print axioms on every public V224 endpoint.
#print DesertOctavian.star
#print DesertOctavian.normSq
#print Generations.octB
#print DesertOctavian.latticeVec
#print DesertOctavian.physicalVec
#print DesertOctavian.castZ
#print DesertOctavian.latticeN
#print DesertOctavian.VecZ
#print DesertOctavian.VecR
#print DesertOctavian.V224.e0
#print DesertOctavian.V224.imPart
#print DesertOctavian.V224.unitCoeff
#check @DesertOctavian.V224.star_quadratic
#check @DesertOctavian.V224.normSq_re_im
#check @DesertOctavian.V224.actual_octavian_page_quadratic
#check @DesertOctavian.V224.latticeN_trace_sq_eq_iff_coeff
#check @DesertOctavian.V224.trace_sq_eq_coeff_single_counterexamples
#print axioms DesertOctavian.V224.e0
#print axioms DesertOctavian.V224.imPart
#print axioms DesertOctavian.V224.unitCoeff
#print axioms DesertOctavian.V224.star_quadratic
#print axioms DesertOctavian.V224.normSq_re_im
#print axioms DesertOctavian.V224.imPart_eq_zero_iff
#print axioms DesertOctavian.V224.physicalVec_latticeVec_trace
#print axioms DesertOctavian.V224.physicalVec_latticeVec_star_self
#print axioms DesertOctavian.V224.physicalVec_latticeVec_four_normSq_imPart
#print axioms DesertOctavian.V224.latticeN_trace_sq_le
#print axioms DesertOctavian.V224.latticeN_trace_sq_eq_iff_imPart
#print axioms DesertOctavian.V224.latticeN_trace_sq_eq_iff_scalar
#print axioms DesertOctavian.V224.latticeN_trace_sq_eq_iff_coeff
#print axioms DesertOctavian.V224.octB_col_zero
#print axioms DesertOctavian.V224.latticeVec_unitCoeff
#print axioms DesertOctavian.V224.trace_sq_eq_coeff_single_counterexamples
#print axioms DesertOctavian.V224.actual_octavian_page_quadratic

-- Non-vacuity sanity in the kernel (decide, no native code): the identity
-- octavian unitCoeff attains equality; e0 (a sixth root of unity) does not.
example : DesertOctavian.latticeN DesertOctavian.V224.unitCoeff = 1 := by decide
example : DesertOctavian.latticeN (Pi.single 0 1) = 1 := by decide
