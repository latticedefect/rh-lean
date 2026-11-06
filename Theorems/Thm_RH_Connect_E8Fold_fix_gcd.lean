-- GENERATED statement from intake/raw/plans_2026-11-01/e8fold/E8Fold.lean@3fa75e06 (whole file; commit 3fa75e06, E8 fold (canonical for gR_golden, goldE8_trace, coxE8_isometry, cartanE8_symm, c6_pow_five)) :: RH.Connect.E8Fold.fix_gcd
-- (intake copy intake/raw/plans_2026-11-01/e8fold/E8Fold.lean; laid out at the pin as module Plans.Nov01.E8Fold = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Fold_fix_gcd
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Fold

section
open Matrix

/-- If `g ^ a` and `g ^ b` both fix `v`, then `g ^ gcd a b` fixes `v`. -/
@[blueprint "thm:rh-connect-e8fold-fix-gcd"]
theorem fix_gcd (g : Matrix (Fin 8) (Fin 8) ℚ) (v : Fin 8 → ℚ) (a b : ℕ) (ha : (g ^ a) *ᵥ v = v)
    (hb : (g ^ b) *ᵥ v = v) : (g ^ Nat.gcd a b) *ᵥ v = v := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Fold_fix_gcd.solution

end

end RH.Connect.E8Fold
