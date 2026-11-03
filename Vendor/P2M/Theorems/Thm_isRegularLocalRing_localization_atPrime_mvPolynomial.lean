import Mathlib
import P2M.Util
import Vendor.P2M.Sol.S_isRegularLocalRing_localization_atPrime_mvPolynomial

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem isRegularLocalRing_localization_atPrime_mvPolynomial
    (k : Type*) [Field k] (n : ℕ) (q : Ideal (MvPolynomial (Fin n) k)) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by p2m_exact_reverting @_root_.P2MW.S_isRegularLocalRing_localization_atPrime_mvPolynomial.solution
