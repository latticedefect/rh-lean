-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean@3fa75e06 (whole file; commit 3fa75e06, E8 Coxeter arithmetic (canonical for coxE8_phi30)) :: RH.Connect.E8Arithmetic.mckay_120_is_exponent_sum
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean; laid out at the pin as module Plans.Nov01.E8Arithmetic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Arithmetic_mckay_120_is_exponent_sum
import Definitions.Def_RH_Lattice_E8Arithmetic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- The sum of squares of the E8 marks equals the sum of the E8 exponents, both 120. -/
@[blueprint "thm:rh-connect-e8arithmetic-mckay-120-is-exponent-sum"]
theorem mckay_120_is_exponent_sum : ∑ i, e8Marks i ^ 2 = ∑ m ∈ e8Exponents, (m : ℤ) := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Arithmetic_mckay_120_is_exponent_sum.solution

end

end RH.Connect.E8Arithmetic
