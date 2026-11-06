-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean@3fa75e06 (whole file; commit 3fa75e06, E8 Coxeter arithmetic (canonical for coxE8_phi30)) :: RH.Connect.E8Arithmetic.fib_ranks_chain
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean; laid out at the pin as module Plans.Nov01.E8Arithmetic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Arithmetic_fib_ranks_chain
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.Divisors

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- `Nat.fib 40 % 41 = 0`, `Nat.fib 84 % 83 = 0`, `Nat.fib 168 % 167 = 0`, and no proper divisor d of 168 has `Nat.fib d % 167 = 0`. -/
@[blueprint "thm:rh-connect-e8arithmetic-fib-ranks-chain"]
theorem fib_ranks_chain :
    Nat.fib 40 % 41 = 0 ∧ Nat.fib 84 % 83 = 0 ∧ Nat.fib 168 % 167 = 0 ∧
    (∀ d ∈ Nat.divisors 168, d < 168 → Nat.fib d % 167 ≠ 0) := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Arithmetic_fib_ranks_chain.solution

end

end RH.Connect.E8Arithmetic
