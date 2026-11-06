-- GENERATED statement from intake/raw/plans_2026-11-01/e8fold/E8Fold.lean@3fa75e06 (whole file; commit 3fa75e06, E8 fold (canonical for gR_golden, goldE8_trace, coxE8_isometry, cartanE8_symm, c6_pow_five)) :: RH.Connect.E8Fold.vR_mulVec
-- (intake copy intake/raw/plans_2026-11-01/e8fold/E8Fold.lean; laid out at the pin as module Plans.Nov01.E8Fold = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Fold_vR_mulVec
import Definitions.Def_RH_Lattice_E8Fold
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Fold

section
open Matrix
open Module LinearMap

/-- `vR (M *ᵥ v) = ((Int.castRingHom ℝ).mapMatrix M) *ᵥ vR v`. -/
@[blueprint "thm:rh-connect-e8fold-vr-mulvec"]
theorem vR_mulVec (M : Matrix (Fin 8) (Fin 8) ℤ) (v : V) :
    vR (M *ᵥ v) = ((Int.castRingHom ℝ).mapMatrix M) *ᵥ vR v := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Fold_vR_mulVec.solution

end

end RH.Connect.E8Fold
