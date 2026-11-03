import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_AdditiveCharacter
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_norm_artinHasseEvalAt_eta_sub_one_le

open PowerSeries IsUltrametricDist
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]
attribute [local instance] FiniteFields.Dwork.dw4e2TraceLimitResiduePrimeAlgebra

theorem FiniteFields.Dwork.norm_artinHasseEvalAt_eta_sub_one_le (D : WittVector p (CoefficientRing k p))
    (hD : WittVector.frobenius D = D) (m : ℕ)
    (hD0 : ‖cyclotomicCoefficientMap k p (D.coeff 0)‖
      ≤ ‖(p : DworkCyclotomicField k p)‖ ^ (2 * m + 2)) :
    ‖artinHasseEvalAt k p D (dworkArtinHasseParameter k p) - 1‖
      ≤ ‖(p : DworkCyclotomicField k p)‖ ^ m := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_norm_artinHasseEvalAt_eta_sub_one_le.solution
