-- GENERATED statement from intake/raw/plans_2026-11-01/e8fold/E8Fold.lean@3fa75e06 (whole file; commit 3fa75e06, E8 fold (canonical for gR_golden, goldE8_trace, coxE8_isometry, cartanE8_symm, c6_pow_five)) :: RH.Connect.E8Fold.orbit_ncard
-- (intake copy intake/raw/plans_2026-11-01/e8fold/E8Fold.lean; laid out at the pin as module Plans.Nov01.E8Fold = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Fold_orbit_ncard
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Operations
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Fold

section
open Matrix

/-- If $g^n=1$ and no proper divisor power fixes v, the orbit of v under g has exactly n elements. -/
@[blueprint "thm:rh-connect-e8fold-orbit-ncard"]
theorem orbit_ncard (g : Matrix (Fin 8) (Fin 8) ℚ) (n : ℕ) (hn : 0 < n) (hg : g ^ n = 1) (v : Fin 8 → ℚ)
    (h : ∀ d, 0 < d → d < n → d ∣ n → (g ^ d) *ᵥ v ≠ v) :
    (Set.range fun k : ℕ => (g ^ k) *ᵥ v).ncard = n := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Fold_orbit_ncard.solution

end

end RH.Connect.E8Fold
