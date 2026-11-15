-- GENERATED statement from intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean@36bd3202 (whole file; commit 36bd3202, plans 2026-11-11/ihara km: IharaKM) :: RH.IharaKM.incidence_transpose_mul_self
-- (intake copy intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean; laid out at the pin as module Plans.Nov11.IharaKM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_incidence_transpose_mul_self
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (X : E → Matrix κ κ 𝕜)

omit [Fintype V] [DecidableEq E] in
@[blueprint "thm:rh-iharakm-incidence-transpose-mul-self"]
theorem incidence_transpose_mul_self (f : E → V) (v w : V) :
    ((of fun e v => if f e = v then (1 : 𝕜) else 0 : Matrix E V 𝕜)ᵀ *
      (of fun e v => if f e = v then (1 : 𝕜) else 0 : Matrix E V 𝕜)) v w =
      if v = w then ((Finset.univ.filter fun e => f e = v).card : 𝕜) else 0 := by p2m_exact_reverting @P2MW.S_RH_IharaKM_incidence_transpose_mul_self.solution

end

end RH.IharaKM
