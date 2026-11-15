-- GENERATED statement from intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean@36bd3202 (whole file; commit 36bd3202, plans 2026-11-11/ihara km: IharaKM) :: RH.IharaKM.W_bf
-- (intake copy intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean; laid out at the pin as module Plans.Nov11.IharaKM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_W_bf
import Definitions.Def_U63_IharaKM
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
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

/-- Reversed `e` (which ends at `s e`) to forward `e'`: `(X e)⁻¹` when `s e = s e'` and `e' ≠ e`. -/
@[blueprint "thm:rh-iharakm-w-bf"]
theorem W_bf (i j : κ) (e e' : E) :
    W G X (Sum.inr (i, e)) (Sum.inl (j, e')) = if G.s e = G.s e' ∧ e' ≠ e then (X e)⁻¹ i j else 0 := by p2m_exact_reverting @P2MW.S_RH_IharaKM_W_bf.solution

end

end RH.IharaKM
