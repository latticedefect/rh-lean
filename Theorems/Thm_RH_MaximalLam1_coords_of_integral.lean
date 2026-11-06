-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean@12f6c46d (whole file; commit 12f6c46d, the sealed CM order Lam1 m is maximal in H[Q,-1,-(4m+3)] for every prime p = 4m+3 (isMaximalOrder_Lam1)) :: RH.MaximalLam1.coords_of_integral
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean; laid out at the pin as module Plans.Nov06.MaximalLam1 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_MaximalLam1_coords_of_integral
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Logic.Basic

namespace RH.MaximalLam1

section
open scoped Quaternion
open QuaternionAlgebra Polynomial

/-- **The arithmetic of maximality, for a prime `p ≡ 3 (mod 4)`.** -/
@[blueprint "thm:rh-maximallam1-coords-of-integral"]
theorem coords_of_integral (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (q0 q1 q2 q3 : ℚ)
    (h0 : ∃ m : ℤ, 2 * q0 = m) (h1 : ∃ m : ℤ, 2 * q1 = m)
    (h2 : ∃ m : ℤ, q0 - p * q2 = m) (h3 : ∃ m : ℤ, q1 + p * q3 = m)
    (hn : ∃ m : ℤ, q0 ^ 2 + q1 ^ 2 + p * q2 ^ 2 + p * q3 ^ 2 = m)
    (hn' : ∃ m : ℤ, (q0 + 1 / 2) ^ 2 + q1 ^ 2 + p * (q2 + 1 / 2) ^ 2 + p * q3 ^ 2 = m) :
    ∃ a b c d : ℤ, q0 = a + c / 2 ∧ q1 = b + d / 2 ∧ q2 = c / 2 ∧ q3 = d / 2 := by p2m_exact_reverting @P2MW.S_RH_MaximalLam1_coords_of_integral.solution

end

end RH.MaximalLam1
