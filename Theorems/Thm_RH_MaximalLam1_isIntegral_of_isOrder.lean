-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean@12f6c46d (whole file; commit 12f6c46d, the sealed CM order Lam1 m is maximal in H[Q,-1,-(4m+3)] for every prime p = 4m+3 (isMaximalOrder_Lam1)) :: RH.MaximalLam1.isIntegral_of_isOrder
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean; laid out at the pin as module Plans.Nov06.MaximalLam1 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_MaximalLam1_isIntegral_of_isOrder
import Definitions.Def_QuaternionAlgebra_Order
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Rat.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

namespace RH.MaximalLam1

section
open scoped Quaternion
open QuaternionAlgebra Polynomial
variable (m : ℤ)

/-- Elements of an order are integral over `ℤ`. -/
@[blueprint "thm:rh-maximallam1-isintegral-of-isorder"]
theorem isIntegral_of_isOrder {a b : ℚ} {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsOrder Λ) {x : ℍ[ℚ, a, b]}
    (hx : x ∈ Λ) : IsIntegral ℤ x := by p2m_exact_reverting @P2MW.S_RH_MaximalLam1_isIntegral_of_isOrder.solution

end

end RH.MaximalLam1
