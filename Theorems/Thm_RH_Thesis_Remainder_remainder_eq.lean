-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/RemainderProfile.lean@affcf1d (namespace RH.Thesis.Remainder) :: RH.Thesis.Remainder.remainder_eq
-- (intake copy intake/raw/plans_2026-10-31/ricci/RemainderProfile.lean; laid out at the pin as module Plans.Oct31.RemainderProfile = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Remainder_remainder_eq
import Definitions.Def_RH_Thesis_Remainder
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Cast.Defs

namespace RH.Thesis.Remainder

section
open Polynomial
variable {K : Type*} [Field K]

/-- **The remainder is a log-derivative.** -/
@[blueprint "thm:thesis-remainder-remainder-eq"]
theorem remainder_eq (s : Multiset K) (β : K) (hs : ∀ a ∈ s, β - a ≠ 0) (hP : (profile s).eval β ≠ 0) :
    β * (derivative (profile s)).eval β / (profile s).eval β - (Multiset.card s : K) = rem s β := by p2m_exact_reverting @P2MW.S_RH_Thesis_Remainder_remainder_eq.solution

end

end RH.Thesis.Remainder
