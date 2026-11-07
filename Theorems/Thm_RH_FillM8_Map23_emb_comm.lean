-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.Map23.emb_comm
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_Map23_emb_comm
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8
variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  (B : LinearMap.BilinForm ℝ V) (B' : LinearMap.BilinForm ℝ V') {n : ℕ}
  (x : Fin n → V) (x' : Fin n → V') (q α : Fin n → ℝ)

/-- If `T` is self-adjoint for `B` and `T (x k) = lam k • x k`, `T' (x' k) = lam k • x' k`, then `emb (T a) = T' (emb a)`. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the transition map from level 23 to level 67: the embedding commutes with a self-adjoint operator sharing an eigenbasis on both sides. -/
@[blueprint "thm:rh-fillm8-map23-emb-comm"]
theorem emb_comm (T : V →ₗ[ℝ] V) (T' : V' →ₗ[ℝ] V') (lam : Fin n → ℝ) (hT : ∀ a b, B (T a) b = B a (T b))
    (hx : ∀ k, T (x k) = lam k • x k) (hx' : ∀ k, T' (x' k) = lam k • x' k) (a : V) :
    emb B x x' q α (T a) = T' (emb B x x' q α a) := by p2m_exact_reverting @P2MW.S_RH_FillM8_Map23_emb_comm.solution

end

end RH.FillM8.Map23
