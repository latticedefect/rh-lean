import Mathlib
open Complex

-- theta
#check @jacobiTheta
#check @jacobiTheta₂
#check @jacobiTheta_S_smul
#check @jacobiTheta₂_functional_equation
#check @jacobiTheta_two_add
-- Gauss sums
#check @gaussSum
#check @gaussSum_mul_gaussSum_eq_card
#check @gaussSum_sq
#check @ZMod.quadraticChar_card_sqrts
#check @quadraticChar_sq_one
-- quadratic reciprocity, Jacobi symbols
#check @jacobiSym.quadratic_reciprocity
#check @jacobiSym
#check @legendreSym.quadratic_reciprocity
#check @ZMod.χ₄
#check @ZMod.χ₈
-- Dirichlet characters, L functions
#check @DirichletCharacter.LFunction
#check @DirichletCharacter.completedLFunction_one_sub
#check @DirichletCharacter.LFunction_ne_zero_of_one_le_re
#check @DirichletCharacter.LFunction_functional_equation
#check @DirichletCharacter.gaussSum
-- hurwitz zeta
#check @HurwitzZeta.hurwitzZeta
#check @HurwitzZeta.evenKernel_functional_equation
-- sums of squares
#check @Nat.sum_four_squares
#check @Nat.eq_sq_add_sq_iff
#check @ZMod.isSquare_neg_one_iff
-- Eisenstein
#check @EisensteinSeries
#check @ModularForm
#check @CongruenceSubgroup.Gamma0
-- class number
#check @NumberField.classNumber
