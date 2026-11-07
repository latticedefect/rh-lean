-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.Map23.emb_isom
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_Map23_emb_isom
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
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

/-- If Parseval `B a b = ∑ k, B (x k) a * B (x k) b / q k` holds, the `x'` are `B'`-orthogonal, `α k ^ 2 * B' (x' k) (x' k) = q k` and all `q k ≠ 0`, then `B' (emb a) (emb b) = B a b`. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the transition map from level 23 to level 67: the embedding is an isometry given Parseval, orthogonality and the scaling relation. -/
@[blueprint "thm:rh-fillm8-map23-emb-isom"]
theorem emb_isom (hpars : ∀ a b, B a b = ∑ k, B (x k) a * B (x k) b / q k)
    (horth : ∀ k l, k ≠ l → B' (x' k) (x' l) = 0) (hα : ∀ k, α k ^ 2 * B' (x' k) (x' k) = q k)
    (hq : ∀ k, q k ≠ 0) (a b : V) :
    B' (emb B x x' q α a) (emb B x x' q α b) = B a b := by p2m_exact_reverting @P2MW.S_RH_FillM8_Map23_emb_isom.solution

end

end RH.FillM8.Map23
