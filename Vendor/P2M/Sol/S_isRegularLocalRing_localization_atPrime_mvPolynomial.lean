import Mathlib
import Vendor.P2M.Definitions.Def_Mathlib_RingTheory_KmfloorsFiberPolynomialRegularAscent
import Vendor.P2M.Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_isRegularLocalRing_localization_atPrime_mvPolynomial

set_option autoImplicit false

theorem solution (k : Type*) [Field k] (n : ℕ) (q : Ideal (MvPolynomial (Fin n) k)) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  haveI := kmf2_polyasc_isRegularRing_mvPolynomial_fin k n
  exact IsRegularRing.isRegularLocalRing_localization q

end S_isRegularLocalRing_localization_atPrime_mvPolynomial
end P2MW
export P2MW.S_isRegularLocalRing_localization_atPrime_mvPolynomial (solution)
