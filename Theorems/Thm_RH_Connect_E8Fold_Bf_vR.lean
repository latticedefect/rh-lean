-- GENERATED statement from intake/raw/plans_2026-11-01/e8fold/E8Fold.lean@3fa75e06 (whole file; commit 3fa75e06, E8 fold (canonical for gR_golden, goldE8_trace, coxE8_isometry, cartanE8_symm, c6_pow_five)) :: RH.Connect.E8Fold.Bf_vR
-- (intake copy intake/raw/plans_2026-11-01/e8fold/E8Fold.lean; laid out at the pin as module Plans.Nov01.E8Fold = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Fold_Bf_vR
import Definitions.Def_RH_Lattice_E8Fold
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Fold

section
open Matrix
open Module LinearMap

/-- `Bf (vR v) (vR w) = (ip v w : ℝ)`. -/
@[blueprint "thm:rh-connect-e8fold-bf-vr"]
theorem Bf_vR (v w : V) : Bf (vR v) (vR w) = (ip v w : ℝ) := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Fold_Bf_vR.solution

end

end RH.Connect.E8Fold
