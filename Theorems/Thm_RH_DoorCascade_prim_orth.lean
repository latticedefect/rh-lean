-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.prim_orth
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_prim_orth
import Definitions.Def_RH_Tower_DoorCascade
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

/-- If B H H > 0 then the primitive part prim B H D = D - (B D H / B H H) H is B-orthogonal to H. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the primitive part of a class is B-orthogonal to the photon H. -/
@[blueprint "thm:rh-doorcascade-prim-orth"]
theorem prim_orth {B : LinearMap.BilinForm ℝ V} {H : V} (hpos : 0 < B H H) (D : V) :
    B (prim B H D) H = 0 := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_prim_orth.solution

end

end RH.DoorCascade
