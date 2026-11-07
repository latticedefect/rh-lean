-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.hodge_prim_nonpos
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_hodge_prim_nonpos
import Definitions.Def_RH_Tower_DoorCascade
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
open RH.Thesis RH.WeilCS
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- If B H H > 0 and HodgeHyp B H, then B(prim B H D, prim B H D) <= 0 for every D. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — Hodge index: the primitive part of every class has non-positive square. -/
@[blueprint "thm:rh-doorcascade-hodge-prim-nonpos"]
theorem hodge_prim_nonpos {B : LinearMap.BilinForm ℝ V} {H : V} (hpos : 0 < B H H) (hH : HodgeHyp B H) (D : V) :
    B (prim B H D) (prim B H D) ≤ 0 := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_hodge_prim_nonpos.solution

end

end RH.DoorCascade
