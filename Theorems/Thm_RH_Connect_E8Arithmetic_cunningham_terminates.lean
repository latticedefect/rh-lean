-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean@3fa75e06 (whole file; commit 3fa75e06, E8 Coxeter arithmetic (canonical for coxE8_phi30)) :: RH.Connect.E8Arithmetic.cunningham_terminates
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean; laid out at the pin as module Plans.Nov01.E8Arithmetic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Arithmetic_cunningham_terminates
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- If p ≡ 11 mod 30, then 8p+7 is divisible by 5 and is not prime. -/
@[blueprint "thm:rh-connect-e8arithmetic-cunningham-terminates"]
theorem cunningham_terminates {p : ℕ} (h : p % 30 = 11) : 5 ∣ 2 * (2 * (2 * p + 1) + 1) + 1 ∧
    ¬ (2 * (2 * (2 * p + 1) + 1) + 1).Prime := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Arithmetic_cunningham_terminates.solution

end

end RH.Connect.E8Arithmetic
