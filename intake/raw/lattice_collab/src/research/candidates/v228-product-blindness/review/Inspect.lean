import ProductBlindness

-- Reviewer inspection (V228 review-01). Not part of the proof chain.
-- (a) Elaborated bodies of the original objects and fully qualified endpoint
--     statements (pp.fullNames: confirms `star`, `normSq`, ... resolve to the
--     original DesertOctavian/Generations constants, not Mathlib `star` etc.).
-- (b) Standard `#print axioms` on every public endpoint.

set_option pp.fullNames true

#print DesertOctavian.star
#print DesertOctavian.normSq
#print DesertOctavian.octConj
#print Generations.octB
#print Generations.starZ
#print DesertOctavian.latticeVec
#print DesertOctavian.physicalVec
#print DesertOctavian.castZ
#print DesertOctavian.latticeN
#print DesertOctavian.shell
#print DesertOctavian.IsOctavian
#print DesertOctavian.conjCoefficients
#print DesertOctavian.latticeProduct
#check @DesertOctavian.physical_latticeProduct

#print DesertOctavian.V228.polar
#print DesertOctavian.V228.polarC
#print DesertOctavian.V228.e0
#print DesertOctavian.V228.oneC
#check @DesertOctavian.V228.carry_blindness
#check @DesertOctavian.V228.unitList_length
#check @DesertOctavian.V228.unitList_nodup
#check @DesertOctavian.V228.mem_unitList_iff
#check @DesertOctavian.V228.shell_one_eq
#check @DesertOctavian.V228.shell_one_card
#check @DesertOctavian.V228.starZ_latticeVec
#check @DesertOctavian.V228.unit_left_perm
#check @DesertOctavian.V228.unit_right_perm
#check @DesertOctavian.V228.unit_conj_perm
#check @DesertOctavian.V228.degree8_pair_sum
#check @DesertOctavian.V228.degree8_certificate
#check @DesertOctavian.V228.degree8_certificate_phys
#check @DesertOctavian.V228.degree8_certificate_shell
#check @DesertOctavian.V228.polar_phys
#check @DesertOctavian.V228.polar_phys_conj_star

#print axioms DesertOctavian.V228.polar
#print axioms DesertOctavian.V228.polarC
#print axioms DesertOctavian.V228.unitList
#print axioms DesertOctavian.V228.carry_blindness
#print axioms DesertOctavian.V228.unitList_length
#print axioms DesertOctavian.V228.unitList_nodup
#print axioms DesertOctavian.V228.candidates_filter
#print axioms DesertOctavian.V228.mem_candidates
#print axioms DesertOctavian.V228.mem_unitList_iff
#print axioms DesertOctavian.V228.shell_one_eq
#print axioms DesertOctavian.V228.shell_one_card
#print axioms DesertOctavian.V228.starZ_latticeVec
#print axioms DesertOctavian.V228.unit_left_perm
#print axioms DesertOctavian.V228.unit_right_perm
#print axioms DesertOctavian.V228.unit_conj_perm
#print axioms DesertOctavian.V228.sum_polar_oneC
#print axioms DesertOctavian.V228.sum_polar_row
#print axioms DesertOctavian.V228.degree8_pair_sum
#print axioms DesertOctavian.V228.degree8_certificate
#print axioms DesertOctavian.V228.degree8_certificate_phys
#print axioms DesertOctavian.V228.degree8_certificate_shell

-- Normalization note (no extra computation): sum_polar_row gives
-- sum_u polarC r u ^ 8 = 624 for every unit r, and 3 ^ 8 = 6561 > 624, so every
-- polar value between two units lies in {-2, ..., 2}.
