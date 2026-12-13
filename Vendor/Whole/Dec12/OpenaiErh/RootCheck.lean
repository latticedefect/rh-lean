import Vendor.Whole.Dec12.OpenaiErh.ERHDoors
import Theorems.Thm_RH_generalized_riemann_hypothesis

/-!
# Door (b) lands on the GRH root itself

`RootGRH` is `Theorems/Thm_RH_generalized_riemann_hypothesis.lean` with its `import Architect` and `@[blueprint]` lines
removed by `build.sh` (LeanArchitect is not built in this checkout); the statement of `RH.generalized_riemann_hypothesis` is
the file's own. The theorem below has the root's type, read off the constant, so the kernel checks that door (b)'s conclusion
is the root's statement.
-/

set_option autoImplicit false

namespace RH.OpenAIERH

/-- `DirichletCriticalLine` gives the statement of `RH.generalized_riemann_hypothesis`, read off the root constant. -/
theorem generalized_riemann_hypothesis_of_dirichletCriticalLine (h : DirichletCriticalLine) :
    type_of% @RH.generalized_riemann_hypothesis :=
  generalizedRH_of_dirichletCriticalLine h

end RH.OpenAIERH
