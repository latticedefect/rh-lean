-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean@3fa75e06 (whole file; commit 3fa75e06, E8 Coxeter arithmetic (canonical for coxE8_phi30)) :: RH.Connect.E8Arithmetic.mckay_marks
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean; laid out at the pin as module Plans.Nov01.E8Arithmetic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Arithmetic_mckay_marks
import Definitions.Def_RH_Lattice_E8Arithmetic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- For each of `d4`, `e6`, `e7`, `e8`: the affine Cartan matrix kills the marks vector, and the sum of squares of the marks is 8, 24, 48, 120 respectively. -/
@[blueprint "thm:rh-connect-e8arithmetic-mckay-marks"]
theorem mckay_marks :
    d4Aff *ᵥ d4Marks = 0 ∧ ∑ i, d4Marks i ^ 2 = 8 ∧
    e6Aff *ᵥ e6Marks = 0 ∧ ∑ i, e6Marks i ^ 2 = 24 ∧
    e7Aff *ᵥ e7Marks = 0 ∧ ∑ i, e7Marks i ^ 2 = 48 ∧
    e8Aff *ᵥ e8Marks = 0 ∧ ∑ i, e8Marks i ^ 2 = 120 := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Arithmetic_mckay_marks.solution

end

end RH.Connect.E8Arithmetic
