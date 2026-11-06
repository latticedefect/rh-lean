import SpherePacking

open SpherePacking E8 MagicFunction MagicFunction.FourierEigenfunctions

-- headline
#print axioms SpherePacking.MainTheorem
#print axioms E8Packing_density
#print axioms LinearProgrammingBound
#print axioms LinearProgrammingBound'
#print axioms periodic_constant_eq_constant
-- magic function
#print axioms MagicFunction.FourierEigenfunctions.a
#print axioms MagicFunction.FourierEigenfunctions.b
#print axioms MagicFunction.a.Fourier.eig_a
#print axioms MagicFunction.b.Fourier.eig_b
#print axioms MagicFunction.a.SpecialValues.a_zero
#print axioms MagicFunction.b.SpecialValues.b_zero
#print axioms _root_.g
#print axioms g_zero
#print axioms g_zero_eq_fourier_g_zero
#print axioms g_nonpos
#print axioms g_Fourier_nonneg
-- ported-in-full pieces that the headline would rest on
#print axioms Derivative.normalizedDerivOfComplex_E₂
#print axioms Derivative.normalizedDerivOfComplex_E₄
#print axioms Derivative.normalizedDerivOfComplex_E₆
#print axioms Derivative.isZeroAtImInfty_normalizedDerivOfComplex
#print axioms EisensteinSeries.tendsto_E2_atImInfty
#print axioms EisensteinSeries.E2_periodic
#print axioms Function.isRadial_iff_comp_linearIsometryEquiv
