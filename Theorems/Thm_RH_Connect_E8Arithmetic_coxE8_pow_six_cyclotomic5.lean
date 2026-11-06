-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean@3fa75e06 (whole file; commit 3fa75e06, E8 Coxeter arithmetic (canonical for coxE8_phi30)) :: RH.Connect.E8Arithmetic.coxE8_pow_six_cyclotomic5
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean; laid out at the pin as module Plans.Nov01.E8Arithmetic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Arithmetic_coxE8_pow_six_cyclotomic5
import Definitions.Def_RH_Lattice_E8Arithmetic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- `1 + C^6 + (C^6)^2 + (C^6)^3 + (C^6)^4 = 0` for `C = coxE8`. -/
@[blueprint "thm:rh-connect-e8arithmetic-coxe8-pow-six-cyclotomic5"]
theorem coxE8_pow_six_cyclotomic5 :
    1 + coxE8 ^ 6 + (coxE8 ^ 6) ^ 2 + (coxE8 ^ 6) ^ 3 + (coxE8 ^ 6) ^ 4 = 0 := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Arithmetic_coxE8_pow_six_cyclotomic5.solution

end

end RH.Connect.E8Arithmetic
