-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean@12f6c46d (whole file; commit 12f6c46d, the sealed CM order Lam1 m is maximal in H[Q,-1,-(4m+3)] for every prime p = 4m+3 (isMaximalOrder_Lam1)) :: RH.MaximalLam1.trd_nrd_int
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean; laid out at the pin as module Plans.Nov06.MaximalLam1 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_MaximalLam1_trd_nrd_int
import Definitions.Def_RH_MaximalLam1
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

namespace RH.MaximalLam1

section
open scoped Quaternion
open QuaternionAlgebra Polynomial RH.Thesis.Ricci.CMOrders
variable (m : ℤ)

/-- **Integral elements of `BB m` have integral trace and norm.** -/
@[blueprint "thm:rh-maximallam1-trd-nrd-int"]
theorem trd_nrd_int (x : BB m) (hx : IsIntegral ℤ x) : (∃ n : ℤ, 2 * x.re = n) ∧ ∃ n : ℤ, nrd m x = n := by p2m_exact_reverting @P2MW.S_RH_MaximalLam1_trd_nrd_int.solution

end

end RH.MaximalLam1
