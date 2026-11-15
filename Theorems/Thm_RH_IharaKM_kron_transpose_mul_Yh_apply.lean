-- GENERATED statement from intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean@36bd3202 (whole file; commit 36bd3202, plans 2026-11-11/ihara km: IharaKM) :: RH.IharaKM.kron_transpose_mul_Yh_apply
-- (intake copy intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean; laid out at the pin as module Plans.Nov11.IharaKM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_kron_transpose_mul_Yh_apply
import Definitions.Def_U63_IharaKM
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (X : E → Matrix κ κ 𝕜)

omit [DecidableEq V] in
@[blueprint "thm:rh-iharakm-kron-transpose-mul-yh-apply"]
theorem kron_transpose_mul_Yh_apply (M N : Matrix E V 𝕜) (i j : κ) (v v' : V) :
    (((1 : Matrix κ κ 𝕜) ⊗ₖ M)ᵀ * (Yh X * ((1 : Matrix κ κ 𝕜) ⊗ₖ N))) (i, v) (j, v') =
      ∑ e, M e v * ((X e)⁻¹ i j * N e v') := by p2m_exact_reverting @P2MW.S_RH_IharaKM_kron_transpose_mul_Yh_apply.solution

end

end RH.IharaKM
