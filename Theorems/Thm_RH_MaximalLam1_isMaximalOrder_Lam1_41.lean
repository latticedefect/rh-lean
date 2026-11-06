-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean@12f6c46d (whole file; commit 12f6c46d, the sealed CM order Lam1 m is maximal in H[Q,-1,-(4m+3)] for every prime p = 4m+3 (isMaximalOrder_Lam1)) :: RH.MaximalLam1.isMaximalOrder_Lam1_41
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean; laid out at the pin as module Plans.Nov06.MaximalLam1 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_MaximalLam1_isMaximalOrder_Lam1_41
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Quaternion
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder

namespace RH.MaximalLam1

section
open scoped Quaternion
open QuaternionAlgebra Polynomial RH.Thesis.Ricci.CMOrders
variable (m : ℤ)

/-- The case `p = 167` (`m = 41`). -/
@[blueprint "thm:rh-maximallam1-ismaximalorder-lam1-41"]
theorem isMaximalOrder_Lam1_41 : IsMaximalOrder (Lam1 41) := by p2m_exact_reverting @P2MW.S_RH_MaximalLam1_isMaximalOrder_Lam1_41.solution

end

end RH.MaximalLam1
