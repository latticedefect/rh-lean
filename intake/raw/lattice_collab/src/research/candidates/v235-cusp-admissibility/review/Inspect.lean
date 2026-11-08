import CuspAdmissibility

/-! Reviewer-only inspection for the V235 independent review (not part of the candidate).
Prints the exact elaborated statements of the claimed endpoints with their transitive axioms,
and checks a few semantic probes by kernel evaluation. -/

open DesertOctavian DesertOctavian.V228 DesertOctavian.V232 DesertOctavian.V235

-- Definitions (true nearest set, lexsign, rule, rounding, admissibility).
#print DesertOctavian.V235.nearest
#print DesertOctavian.V235.lexsignList
#print DesertOctavian.V235.IsRound
#print DesertOctavian.V235.Q
#print DesertOctavian.V235.cfChain
#print DesertOctavian.V235.Admissible
#print DesertOctavian.V235.TieFree
#print DesertOctavian.V235.QDigits
#print DesertOctavian.V232.gaussChain
#print DesertOctavian.V232.octInv
#print DesertOctavian.V232.node
#print DesertOctavian.V232.phys

-- Endpoint statements.
#check @DesertOctavian.V235.Q_eq_iff
#check @DesertOctavian.V235.Q_sub
#check @DesertOctavian.V235.Q_translate
#check @DesertOctavian.V235.exists_isRound
#check @DesertOctavian.V235.shell_far
#check @DesertOctavian.V235.shell_far_le
#check @DesertOctavian.V235.shell_two
#check @DesertOctavian.V235.shell_cases
#check @DesertOctavian.V235.nearest_eq_zero_of_strict
#check @DesertOctavian.V235.nearest_eq_closed
#check @DesertOctavian.V235.nearest_eq_zero_iff
#check @DesertOctavian.V235.zero_mem_nearest_iff
#check @DesertOctavian.V235.mem_nearest_iff_of_le_half
#check @DesertOctavian.V235.isRound_zero_iff_of_le_half
#check @DesertOctavian.V235.admissible_iff_QDigits
#check @DesertOctavian.V235.admissible_iff_Q
#check @DesertOctavian.V235.admissible_of_tieFree
#check @DesertOctavian.V235.admissible_neg
#check @DesertOctavian.V235.w114_cusp
#check @DesertOctavian.V235.w42_cusp
#check @DesertOctavian.V235.w42_not_tieFree
#check @DesertOctavian.V235.w42_not_lexmax
#check @DesertOctavian.V235.w42_lexmax_image
#check @DesertOctavian.V235.w64_cusp
#check @DesertOctavian.V235.w64_not_tieFree
#check @DesertOctavian.V235.nearest_w42_1
#check @DesertOctavian.V235.nearest_w42_2
#check @DesertOctavian.V235.nearest_w42_3
#check @DesertOctavian.V235.nearest_w64_2
#check @DesertOctavian.V235.nearest_w64_3
#check @DesertOctavian.V235.nodes42_normSq
#check @DesertOctavian.V235.nodes64_normSq
#check @DesertOctavian.V235.nodes114_normSq

-- Named transitive axioms of the endpoints.
#print axioms DesertOctavian.V235.Q
#print axioms DesertOctavian.V235.Q_translate
#print axioms DesertOctavian.V235.mem_nearest_iff_of_le_half
#print axioms DesertOctavian.V235.nearest_eq_zero_iff
#print axioms DesertOctavian.V235.admissible_iff_QDigits
#print axioms DesertOctavian.V235.w114_cusp
#print axioms DesertOctavian.V235.w42_cusp
#print axioms DesertOctavian.V235.w42_not_tieFree
#print axioms DesertOctavian.V235.w42_not_lexmax
#print axioms DesertOctavian.V235.w42_lexmax_image
#print axioms DesertOctavian.V235.w64_cusp
#print axioms DesertOctavian.V235.w64_not_tieFree
#print axioms DesertOctavian.V235.nearest_w42_3
#print axioms DesertOctavian.V235.nearest_w64_3

-- Semantic probes (kernel evaluation).
-- lexsign is the sign of the first nonzero coordinate in order 0..7 (l3core.lexsign).
example : lexsign ![0, 0, 1, -5, 0, 0, 0, 0] = 1 := by decide +kernel
example : lexsign ![0, 0, 0, 0, 0, 0, 0, -1] = -1 := by decide +kernel
example : lexsign 0 = 0 := by decide +kernel
-- The norm-2 ties at the boundary nodes are the points W_3 = 2 x_3 themselves, of norm 2.
example : latticeN W42_3 = 2 ∧ latticeN W64_3 = 2 := by decide +kernel
-- The lexmax image word: its gamma and beta are the negatives of those of w42 (alpha, delta equal).
example : ga42n = -ga42 ∧ be42n = -be42 := by
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩ <;> fin_cases i <;> decide +kernel
