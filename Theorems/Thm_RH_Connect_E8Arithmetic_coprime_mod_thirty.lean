-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean@3fa75e06 (whole file; commit 3fa75e06, E8 Coxeter arithmetic (canonical for coxE8_phi30)) :: RH.Connect.E8Arithmetic.coprime_mod_thirty
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean; laid out at the pin as module Plans.Nov01.E8Arithmetic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Arithmetic_coprime_mod_thirty
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- `Nat.Coprime (n % 30) 30 ↔ Nat.Coprime n 30`. -/
@[blueprint "thm:rh-connect-e8arithmetic-coprime-mod-thirty"]
theorem coprime_mod_thirty (n : ℕ) : Nat.Coprime (n % 30) 30 ↔ Nat.Coprime n 30 := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Arithmetic_coprime_mod_thirty.solution

end

end RH.Connect.E8Arithmetic
