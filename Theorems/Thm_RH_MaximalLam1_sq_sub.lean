-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean@12f6c46d (whole file; commit 12f6c46d, the sealed CM order Lam1 m is maximal in H[Q,-1,-(4m+3)] for every prime p = 4m+3 (isMaximalOrder_Lam1)) :: RH.MaximalLam1.sq_sub
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean; laid out at the pin as module Plans.Nov06.MaximalLam1 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_MaximalLam1_sq_sub
import Definitions.Def_RH_MaximalLam1
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Rat.Defs

namespace RH.MaximalLam1

section
open scoped Quaternion
open QuaternionAlgebra Polynomial RH.Thesis.Ricci.CMOrders
variable (m : ℤ)

@[blueprint "thm:rh-maximallam1-sq-sub"]
theorem sq_sub (x : BB m) : x * x - (2 * x.re : ℚ) • x + algebraMap ℚ (BB m) (nrd m x) = 0 := by p2m_exact_reverting @P2MW.S_RH_MaximalLam1_sq_sub.solution

end

end RH.MaximalLam1
