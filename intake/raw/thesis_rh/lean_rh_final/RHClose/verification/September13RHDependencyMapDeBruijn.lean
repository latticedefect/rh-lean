import RHClose.DependencyMap
import RHClose.BudgetTransformLimit
import RHClose.BudgetDifferential
import RHClose.DeBruijnStrip
import RHClose.LambdaClass
import RHClose.NewmanGeneral

#rhclose_deps 4 RHClose.DeBruijnBudget.deBruijn_budget_prod
  RHClose.BudgetTransformLimit.deBruijn_budget_prod_of_poly
  RHClose.LambdaClass.lambda_le_lambda'
  RHClose.LambdaClass.rh_of_lambda'_nonpos
  RHClose.NewmanGeneral.rh_iff_lambdaDN_Phi_nonpos

#print axioms RHClose.DeBruijnBudget.deBruijn_budget_prod
#print axioms RHClose.BudgetTransformLimit.deBruijn_budget_prod_of_poly
#print axioms RHClose.LambdaClass.lambda_le_lambda'
#print axioms RHClose.LambdaClass.rh_of_lambda'_nonpos
#print axioms RHClose.NewmanGeneral.rh_iff_lambdaDN_Phi_nonpos
