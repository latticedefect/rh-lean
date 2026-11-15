-- GENERATED statement from intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean@36bd3202 (whole file; commit 36bd3202, plans 2026-11-11/ihara km: IharaKM) :: RH.IharaKM.ihara_bass
-- (intake copy intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean; laid out at the pin as module Plans.Nov11.IharaKM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_ihara_bass
import Definitions.Def_U63_IharaKM
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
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

/-- The original Ihara–Bass theorem (`K = 1`, `X = 1`). Proof path: the scalar case of `extended_ihara`. -/
@[blueprint "thm:rh-iharakm-ihara-bass"]
theorem ihara_bass (u : 𝕜) (hu : 1 - u ^ 2 ≠ 0) :
    (1 - u ^ 2) ^ Fintype.card V * (1 - u • W G (fun _ : E => (1 : Matrix Unit Unit 𝕜))).det =
      (1 - u ^ 2) ^ Fintype.card E *
        (1 - u • A G (fun _ : E => (1 : Matrix Unit Unit 𝕜)) + u ^ 2 • (D 𝕜 Unit G - 1)).det := by p2m_exact_reverting @P2MW.S_RH_IharaKM_ihara_bass.solution

end

end RH.IharaKM
