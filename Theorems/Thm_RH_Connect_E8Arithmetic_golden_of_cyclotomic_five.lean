-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean@3fa75e06 (whole file; commit 3fa75e06, E8 Coxeter arithmetic (canonical for coxE8_phi30)) :: RH.Connect.E8Arithmetic.golden_of_cyclotomic_five
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean; laid out at the pin as module Plans.Nov01.E8Arithmetic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Arithmetic_golden_of_cyclotomic_five
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- If g has order dividing 5 with $1+g+g^2+g^3+g^4=0$, then $t=g+g^4$ satisfies $t^2+t-1=0$. -/
@[blueprint "thm:rh-connect-e8arithmetic-golden-of-cyclotomic-five"]
theorem golden_of_cyclotomic_five {R : Type*} [Ring R] (g : R) (h5 : g ^ 5 = 1)
    (hΦ : 1 + g + g ^ 2 + g ^ 3 + g ^ 4 = 0) : (g + g ^ 4) * (g + g ^ 4) + (g + g ^ 4) - 1 = 0 := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Arithmetic_golden_of_cyclotomic_five.solution

end

end RH.Connect.E8Arithmetic
