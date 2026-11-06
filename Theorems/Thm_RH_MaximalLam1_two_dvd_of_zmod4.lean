-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean@12f6c46d (whole file; commit 12f6c46d, the sealed CM order Lam1 m is maximal in H[Q,-1,-(4m+3)] for every prime p = 4m+3 (isMaximalOrder_Lam1)) :: RH.MaximalLam1.two_dvd_of_zmod4
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean; laid out at the pin as module Plans.Nov06.MaximalLam1 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_MaximalLam1_two_dvd_of_zmod4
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

@[blueprint "thm:rh-maximallam1-two-dvd-of-zmod4"]
theorem two_dvd_of_zmod4 {x : ℤ} (h : (x : ZMod 4) = 0 ∨ (x : ZMod 4) = 2) : (2 : ℤ) ∣ x := by p2m_exact_reverting @P2MW.S_RH_MaximalLam1_two_dvd_of_zmod4.solution

end

end RH.MaximalLam1
