-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean@12f6c46d (whole file; commit 12f6c46d, the sealed CM order Lam1 m is maximal in H[Q,-1,-(4m+3)] for every prime p = 4m+3 (isMaximalOrder_Lam1)) :: RH.MaximalLam1.dvd_of_sq_add_sq
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean; laid out at the pin as module Plans.Nov06.MaximalLam1 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_MaximalLam1_dvd_of_sq_add_sq
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Logic.Basic

namespace RH.MaximalLam1

section
open scoped Quaternion
open QuaternionAlgebra Polynomial

/-- `u² + w² ≡ 0 (mod p)` forces `p ∣ u`, `p ∣ w` when `p ≡ 3 (mod 4)` (`−1` is not a square mod `p`). -/
@[blueprint "thm:rh-maximallam1-dvd-of-sq-add-sq"]
theorem dvd_of_sq_add_sq (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (u w : ℤ) (h : (p : ℤ) ∣ u ^ 2 + w ^ 2) :
    (p : ℤ) ∣ u ∧ (p : ℤ) ∣ w := by p2m_exact_reverting @P2MW.S_RH_MaximalLam1_dvd_of_sq_add_sq.solution

end

end RH.MaximalLam1
