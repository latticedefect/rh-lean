-- GENERATED statement from intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean@36bd3202 (whole file; commit 36bd3202, plans 2026-11-11/ihara km: IharaKM) :: RH.IharaKM.A_apply
-- (intake copy intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean; laid out at the pin as module Plans.Nov11.IharaKM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_A_apply
import Definitions.Def_U63_IharaKM
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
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

/-- `A(v, v') = Σ_{e : v → v'} X e + Σ_{e : v' → v} (X e)⁻¹`, blockwise (Matsuura–Ohta (2.12)). -/
@[blueprint "thm:rh-iharakm-a-apply"]
theorem A_apply (i j : κ) (v v' : V) :
    A G X (i, v) (j, v') =
      ∑ e, ((if G.s e = v ∧ G.t e = v' then X e i j else 0) +
        (if G.t e = v ∧ G.s e = v' then (X e)⁻¹ i j else 0)) := by p2m_exact_reverting @P2MW.S_RH_IharaKM_A_apply.solution

end

end RH.IharaKM
