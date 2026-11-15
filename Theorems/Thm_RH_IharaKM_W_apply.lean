-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean@75a7bd91 (whole file; commit 75a7bd91, plans 2026-11-15/wilson cycles: WilsonCycles) :: RH.IharaKM.W_apply
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean; laid out at the pin as module Plans.Nov15.WilsonCycles = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_W_apply
import Definitions.Def_U63_IharaKM
import Definitions.Def_U63_WilsonCycles
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Sum

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E) (X : E → Matrix κ κ 𝕜)

/-- The edge matrix `W` in terms of directed edges: its block from `d` to `d'` is the transport along `d` when `d'` may
follow `d`, and zero otherwise (`W_ff`, `W_fb`, `W_bf`, `W_bb` in one statement). -/
@[blueprint "thm:rh-iharakm-w-apply"]
theorem W_apply (i j : κ) (d d' : E ⊕ E) :
    W G X (Equiv.prodSumDistrib κ E E (i, d)) (Equiv.prodSumDistrib κ E E (j, d')) =
      if Follows G d d' then link X d i j else 0 := by p2m_exact_reverting @P2MW.S_RH_IharaKM_W_apply.solution

end

end RH.IharaKM
