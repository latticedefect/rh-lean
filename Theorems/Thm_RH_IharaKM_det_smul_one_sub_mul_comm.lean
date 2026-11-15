-- GENERATED statement from intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean@36bd3202 (whole file; commit 36bd3202, plans 2026-11-11/ihara km: IharaKM) :: RH.IharaKM.det_smul_one_sub_mul_comm
-- (intake copy intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean; laid out at the pin as module Plans.Nov11.IharaKM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_det_smul_one_sub_mul_comm
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (X : E → Matrix κ κ 𝕜)
variable {X}

/-- Weinstein–Aronszajn with a nonzero scalar: `det(c − X Y) · c^{|n|} = c^{|m|} · det(c − Y X)`. -/
@[blueprint "thm:rh-iharakm-det-smul-one-sub-mul-comm"]
theorem det_smul_one_sub_mul_comm {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Xm : Matrix m n 𝕜) (Ym : Matrix n m 𝕜) {c : 𝕜} (hc : c ≠ 0) :
    (c • (1 : Matrix m m 𝕜) - Xm * Ym).det * c ^ Fintype.card n =
      c ^ Fintype.card m * (c • (1 : Matrix n n 𝕜) - Ym * Xm).det := by p2m_exact_reverting @P2MW.S_RH_IharaKM_det_smul_one_sub_mul_comm.solution

end

end RH.IharaKM
