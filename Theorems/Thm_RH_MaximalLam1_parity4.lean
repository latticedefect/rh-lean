-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean@12f6c46d (whole file; commit 12f6c46d, the sealed CM order Lam1 m is maximal in H[Q,-1,-(4m+3)] for every prime p = 4m+3 (isMaximalOrder_Lam1)) :: RH.MaximalLam1.parity4
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean; laid out at the pin as module Plans.Nov06.MaximalLam1 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_MaximalLam1_parity4
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.ZMod.Defs

namespace RH.MaximalLam1

section
open scoped Quaternion
open QuaternionAlgebra Polynomial

@[blueprint "thm:rh-maximallam1-parity4"]
theorem parity4 : ∀ a b c d : ZMod 4, a ^ 2 + b ^ 2 + 3 * c ^ 2 + 3 * d ^ 2 = 0 →
    (a + 1) ^ 2 + b ^ 2 + 3 * (c + 1) ^ 2 + 3 * d ^ 2 = 0 →
    (a - c = 0 ∨ a - c = 2) ∧ (b - d = 0 ∨ b - d = 2) := by p2m_exact_reverting @P2MW.S_RH_MaximalLam1_parity4.solution

end

end RH.MaximalLam1
