-- GENERATED statement from intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean@36bd3202 (whole file; commit 36bd3202, plans 2026-11-11/ihara km: IharaKM) :: RH.IharaKM.gKM_det_mul_zeta
-- (intake copy intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean; laid out at the pin as module Plans.Nov11.IharaKM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_gKM_det_mul_zeta
import Definitions.Def_U63_IharaKM
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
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
variable (X)

/-- The same in terms of `ζ_G(q; X)`: `det(M − q A_X) · ζ_G(q; X) = (1 − q²)^{K·n_V} / (1 − q²)^{K·n_E}` when
`det(1 − q W_X) ≠ 0`. Proof path: the zeta form of the bridge. -/
@[blueprint "thm:rh-iharakm-gkm-det-mul-zeta"]
theorem gKM_det_mul_zeta (hX : ∀ e, IsUnit (X e).det) (q : 𝕜) (hq : 1 - q ^ 2 ≠ 0)
    (hW : (1 - q • W G X).det ≠ 0) :
    (kmMass G q - q • A G X).det * zeta G X q =
      (1 - q ^ 2) ^ (Fintype.card κ * Fintype.card V) / (1 - q ^ 2) ^ (Fintype.card κ * Fintype.card E) := by p2m_exact_reverting @P2MW.S_RH_IharaKM_gKM_det_mul_zeta.solution

end

end RH.IharaKM
