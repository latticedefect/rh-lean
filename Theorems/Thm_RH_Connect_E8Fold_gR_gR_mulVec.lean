-- GENERATED statement from intake/raw/plans_2026-11-01/e8fold/E8Fold.lean@3fa75e06 (whole file; commit 3fa75e06, E8 fold (canonical for gR_golden, goldE8_trace, coxE8_isometry, cartanE8_symm, c6_pow_five)) :: RH.Connect.E8Fold.gR_gR_mulVec
-- (intake copy intake/raw/plans_2026-11-01/e8fold/E8Fold.lean; laid out at the pin as module Plans.Nov01.E8Fold = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Fold_gR_gR_mulVec
import Definitions.Def_RH_Lattice_E8Fold
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Fold

section
open Matrix
open Module LinearMap

/-- `gR *ᵥ (gR *ᵥ x) = x - gR *ᵥ x`. -/
@[blueprint "thm:rh-connect-e8fold-gr-gr-mulvec"]
theorem gR_gR_mulVec (x : Fin 8 → ℝ) : gR *ᵥ (gR *ᵥ x) = x - gR *ᵥ x := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Fold_gR_gR_mulVec.solution

end

end RH.Connect.E8Fold
