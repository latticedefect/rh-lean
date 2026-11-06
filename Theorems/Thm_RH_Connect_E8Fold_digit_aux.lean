-- GENERATED statement from intake/raw/plans_2026-11-01/e8fold/E8Fold.lean@3fa75e06 (whole file; commit 3fa75e06, E8 fold (canonical for gR_golden, goldE8_trace, coxE8_isometry, cartanE8_symm, c6_pow_five)) :: RH.Connect.E8Fold.digit_aux
-- (intake copy intake/raw/plans_2026-11-01/e8fold/E8Fold.lean; laid out at the pin as module Plans.Nov01.E8Fold = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Fold_digit_aux
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Fold

section
open Matrix

/-- If `c = a0 + 13 * (a1 + 13 * (… + 13 * a7))` with every digit `ai < 13`, then the base-13 digits of `c` are `a0, …, a7`. -/
@[blueprint "thm:rh-connect-e8fold-digit-aux"]
theorem digit_aux (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) (h0 : a0 < 13) (h1 : a1 < 13) (h2 : a2 < 13) (h3 : a3 < 13)
    (h4 : a4 < 13) (h5 : a5 < 13) (h6 : a6 < 13) (h7 : a7 < 13) (c : ℕ)
    (hc : c = a0 + 13 * (a1 + 13 * (a2 + 13 * (a3 + 13 * (a4 + 13 * (a5 + 13 * (a6 + 13 * a7))))))) :
    c % 13 = a0 ∧ c / 13 % 13 = a1 ∧ c / 13 ^ 2 % 13 = a2 ∧ c / 13 ^ 3 % 13 = a3 ∧ c / 13 ^ 4 % 13 = a4 ∧
    c / 13 ^ 5 % 13 = a5 ∧ c / 13 ^ 6 % 13 = a6 ∧ c / 13 ^ 7 % 13 = a7 := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Fold_digit_aux.solution

end

end RH.Connect.E8Fold
