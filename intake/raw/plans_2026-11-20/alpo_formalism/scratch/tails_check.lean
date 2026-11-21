import FamilyDoor
open DirichletCharacter
#check @Differentiable.finset_prod
#check @Differentiable.fun_finset_prod
#check @Differentiable.finsetProd
#check @ArithmeticFunction.LSeriesSummable_vonMangoldt
#check @RH.riemann_hypothesis_of_zeta_ne_zero
#check @DirichletCharacter.norm_le_one
#check @Finset.sum_filter_of_ne
#check @Finset.mul_prod_erase
#check @RH.FamilyDoor.SC
#print RH.FamilyDoor.gC
#check @RH.FamilyDoor.LSeries_twist_eq_neg_logDeriv
#check @deriv_conj_conj
#check @AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
#check @riemannZeta_one_ne_zero
#check @Complex.conj_eq_iff_im
example : Filter.NeBot (nhdsWithin (2:ℂ) {2}ᶜ) := inferInstance
