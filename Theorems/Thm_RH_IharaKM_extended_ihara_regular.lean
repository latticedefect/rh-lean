-- GENERATED statement from intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean@36bd3202 (whole file; commit 36bd3202, plans 2026-11-11/ihara km: IharaKM) :: RH.IharaKM.extended_ihara_regular
-- (intake copy intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean; laid out at the pin as module Plans.Nov11.IharaKM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_extended_ihara_regular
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

/-- On a `(q + 1)`-regular graph, `D − 1 = q`, and the Ihara–Bass operator is `1 − u A + q u²`; for `K = 1`,
`X = 1` its eigen-factors are the local Ihara factors `1 − λ u + q u²` (the Hecke pencil `RH.WilsonPencil.pencil` at
`q = 2`). Proof path: the form of `extended_ihara` on the Brandt graphs. -/
@[blueprint "thm:rh-iharakm-extended-ihara-regular"]
theorem extended_ihara_regular (hX : ∀ e, IsUnit (X e).det) (q : ℕ) (hreg : ∀ v, deg G v = q + 1) (u : 𝕜)
    (hu : 1 - u ^ 2 ≠ 0) :
    (1 - u ^ 2) ^ (Fintype.card κ * Fintype.card V) * (1 - u • W G X).det =
      (1 - u ^ 2) ^ (Fintype.card κ * Fintype.card E) *
        (1 - u • A G X + ((q : 𝕜) * u ^ 2) • (1 : Matrix (κ × V) (κ × V) 𝕜)).det := by p2m_exact_reverting @P2MW.S_RH_IharaKM_extended_ihara_regular.solution

end

end RH.IharaKM
