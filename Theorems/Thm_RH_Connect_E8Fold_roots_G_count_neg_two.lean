-- GENERATED statement from intake/raw/plans_2026-11-01/e8fold/E8Fold.lean@3fa75e06 (whole file; commit 3fa75e06, E8 fold (canonical for gR_golden, goldE8_trace, coxE8_isometry, cartanE8_symm, c6_pow_five)) :: RH.Connect.E8Fold.roots_G_count_neg_two
-- (intake copy intake/raw/plans_2026-11-01/e8fold/E8Fold.lean; laid out at the pin as module Plans.Nov01.E8Fold = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Fold_roots_G_count_neg_two
import Definitions.Def_RH_Lattice_E8Fold
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Fold

section
open Matrix
open Module LinearMap

/-- Exactly 120 roots have `ip v (goldE8 *ᵥ v) = -2`. -/
@[blueprint "thm:rh-connect-e8fold-roots-g-count-neg-two"]
theorem roots_G_count_neg_two : roots.countP (fun v => decide (ip v (goldE8 *ᵥ v) = -2)) = 120 := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Fold_roots_G_count_neg_two.solution

end

end RH.Connect.E8Fold
