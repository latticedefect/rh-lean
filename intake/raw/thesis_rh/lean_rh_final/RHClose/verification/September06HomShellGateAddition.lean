import RHClose.HomShellArithmetic167


-- 2026-09-06: complete quaternion shells and exact Brandt energy normalization.
-- All 773 Data/Finite public helpers were separately audited; see verification/September06HomShellRootAxiomAudit.json.
#print axioms RHClose.quadraticValue
#print axioms RHClose.quadraticValue_linear_combination
#print axioms RHClose.scaled_quadraticValue_eq_sum_sq
#print axioms RHClose.quadraticValue_nonneg_of_scaled_sos
#print axioms RHClose.coordinate_sq_bound_of_scaled_inverse
#print axioms RHClose.int_mem_Icc_of_sq_lt_sq_succ
#print axioms RHClose.int_mem_Icc_of_scaled_sq_bound
#print axioms RHClose.integerBox
#print axioms RHClose.quadraticShell
#print axioms RHClose.mem_integerBox_iff
#print axioms RHClose.mem_quadraticShell_iff
#print axioms RHClose.mem_quadraticShell_iff_of_scaled_inverse
#print axioms RHClose.HomShellData167.ClassIndex
#print axioms RHClose.HomShellData167.Coordinate
#print axioms RHClose.HomShellData167.normWeight
#print axioms RHClose.HomShellData167.normDiagonal
#print axioms RHClose.HomShellData167.hessian
#print axioms RHClose.HomShellData167.scaledInverse
#print axioms RHClose.HomShellData167.homBasis
#print axioms RHClose.HomShellData167.latticeNorm
#print axioms RHClose.HomShellData167.coordinateBound
#print axioms RHClose.HomShellData167.hessian_symmetric
#print axioms RHClose.HomShellData167.hessian_mul_scaledInverse
#print axioms RHClose.HomShellData167.latticeNorm_pos
#print axioms RHClose.HomShellData167.hessian_basis_factorization
#print axioms RHClose.HomShellData167.homBasis_det_ne_zero
#print axioms RHClose.HomShellData167.scaledInverse_diagonal_pos
#print axioms RHClose.HomShellData167.coordinateBound_nonneg
#print axioms RHClose.HomShellData167.coordinateBound_tight
#print axioms RHClose.HomShellFinite167.hessian_factorization_pointwise
#print axioms RHClose.HomShellFinite167.normDiagonal_diag_nonneg
#print axioms RHClose.HomShellFinite167.hessian_quadraticValue_nonneg
#print axioms RHClose.HomShellFinite167.homShell
#print axioms RHClose.HomShellFinite167.mem_homShell_iff
#print axioms RHClose.HomShellFinite167.homShell_card_eq_brandt
#print axioms RHClose.HomShellArithmetic167.AmbientQuaternion
#print axioms RHClose.HomShellArithmetic167.reducedNorm
#print axioms RHClose.HomShellArithmetic167.reducedNorm_eq_coordinates
#print axioms RHClose.HomShellArithmetic167.coefficientCoordinates
#print axioms RHClose.HomShellArithmetic167.beta
#print axioms RHClose.HomShellArithmetic167.normalizedReducedNorm
#print axioms RHClose.HomShellArithmetic167.normalizedReducedNorm_eq_quadraticValue_div_two
#print axioms RHClose.HomShellArithmetic167.beta_injective
#print axioms RHClose.HomShellArithmetic167.mem_homShell_iff_normalizedReducedNorm_eq_two
#print axioms RHClose.HomShellArithmetic167.quaternionShell
#print axioms RHClose.HomShellArithmetic167.mem_quaternionShell_iff
#print axioms RHClose.HomShellArithmetic167.quaternionShell_card_eq_brandt
#print axioms RHClose.HomShellArithmetic167.brandtConductance_eq_quaternionShell
#print axioms RHClose.HomShellArithmetic167.rawBrandtDirichlet
#print axioms RHClose.HomShellArithmetic167.quaternionShellEnergy
#print axioms RHClose.HomShellArithmetic167.rawBrandtDirichlet_eq_quaternionShellEnergy
#print axioms RHClose.HomShellArithmetic167.normalizedBrandtDirichlet
#print axioms RHClose.HomShellArithmetic167.normalizedBrandtDirichlet_eq_quaternionShellEnergy
