-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean@12f6c46d (whole file; commit 12f6c46d, the sealed CM order Lam1 m is maximal in H[Q,-1,-(4m+3)] for every prime p = 4m+3 (isMaximalOrder_Lam1)) :: RH.MaximalLam1.isMaximalOrder_Lam1
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean; laid out at the pin as module Plans.Nov06.MaximalLam1 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_MaximalLam1_isMaximalOrder_Lam1
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Logic.Basic
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder

namespace RH.MaximalLam1

section
open scoped Quaternion
open QuaternionAlgebra Polynomial RH.Thesis.Ricci.CMOrders
variable (m : ℤ)

/-- **`Lam1 m` is a maximal order of `ℍ[ℚ, −1, −p]` for every prime `p = 4m + 3`.** -/
@[blueprint "thm:rh-maximallam1-ismaximalorder-lam1"]
theorem isMaximalOrder_Lam1 (p : ℕ) [Fact p.Prime] (hpm : (p : ℤ) = 4 * m + 3) : IsMaximalOrder (Lam1 m) := by p2m_exact_reverting @P2MW.S_RH_MaximalLam1_isMaximalOrder_Lam1.solution

end

end RH.MaximalLam1
