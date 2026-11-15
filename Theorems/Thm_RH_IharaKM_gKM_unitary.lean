-- GENERATED statement from intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean@36bd3202 (whole file; commit 36bd3202, plans 2026-11-11/ihara km: IharaKM) :: RH.IharaKM.gKM_unitary
-- (intake copy intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean; laid out at the pin as module Plans.Nov11.IharaKM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_gKM_unitary
import Definitions.Def_U63_IharaKM
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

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

/-- **The graph Kazakov–Migdal model with unitary links.** For `U e ∈ U(N)` and the tuning (3.9), the determinant of
the scalar operator with links `U e ⊗ U e†` is the extended Ihara determinant:
`(1 − q²)^{N²·n_E} det(M − q A_U) = (1 − q²)^{N²·n_V} det(1 − q W_U)`.
Proof path: Matsuura–Ohta's identity of the gKM partition function's integrand with `ζ_G(q; U)^{1/2}`. -/
@[blueprint "thm:rh-iharakm-gkm-unitary"]
theorem gKM_unitary {N : ℕ} (U : E → Matrix (Fin N) (Fin N) ℂ) (hU : ∀ e, U e ∈ unitaryGroup (Fin N) ℂ)
    (q : ℂ) (hq : 1 - q ^ 2 ≠ 0) :
    (1 - q ^ 2) ^ (N ^ 2 * Fintype.card E) * (kmMass G q - q • A G (fun e => linkAd (U e))).det =
      (1 - q ^ 2) ^ (N ^ 2 * Fintype.card V) * (1 - q • W G (fun e => linkAd (U e))).det := by p2m_exact_reverting @P2MW.S_RH_IharaKM_gKM_unitary.solution

end

end RH.IharaKM
