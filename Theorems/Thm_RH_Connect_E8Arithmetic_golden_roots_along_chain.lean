-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean@3fa75e06 (whole file; commit 3fa75e06, E8 Coxeter arithmetic (canonical for coxE8_phi30)) :: RH.Connect.E8Arithmetic.golden_roots_along_chain
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean; laid out at the pin as module Plans.Nov01.E8Arithmetic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Arithmetic_golden_roots_along_chain
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- `X² + X − 1` has a root in `ZMod 41` and none in `ZMod 83` or `ZMod 167`. -/
@[blueprint "thm:rh-connect-e8arithmetic-golden-roots-along-chain"]
theorem golden_roots_along_chain :
    (∃ t : ZMod 41, t ^ 2 + t - 1 = 0) ∧ ¬ (∃ t : ZMod 83, t ^ 2 + t - 1 = 0) ∧ ¬ (∃ t : ZMod 167, t ^ 2 + t - 1 = 0) := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Arithmetic_golden_roots_along_chain.solution

end

end RH.Connect.E8Arithmetic
