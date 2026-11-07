-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.A.cosh_eq_neg_I_mul_sinh_add
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_A_cosh_eq_neg_I_mul_sinh_add
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init

namespace RH.Counting.A

section
open Complex

/-- For complex z, cosh z = -i · sinh(z + iπ/2). -/
@[blueprint "thm:rh-counting-a-cosh-eq-neg-i-mul-sinh-add"]
theorem cosh_eq_neg_I_mul_sinh_add (z : ℂ) :
    Complex.cosh z = -I * Complex.sinh (z + (Real.pi : ℂ) / 2 * I) := by p2m_exact_reverting @P2MW.S_RH_Counting_A_cosh_eq_neg_I_mul_sinh_add.solution

end

end RH.Counting.A
