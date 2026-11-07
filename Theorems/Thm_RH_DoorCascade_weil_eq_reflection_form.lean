-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.weil_eq_reflection_form
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_weil_eq_reflection_form
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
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
open RH.Thesis RH.NaturalHodge

/-- For a HodgeCore C with natural data n, a window g with zero pole moment satisfies weilForm x g = -(C.B x (n.F x (C.U x g)) (C.U x g)); this uses that the Fricke map fixes C.U x g (F_U_fix). Proof path: rh_of_natural (a NaturalHodgeRealisation implies RH) — for a window with zero pole moment the Weil form equals minus the Fricke-twisted form of its image, because the Fricke map fixes that image. -/
@[blueprint "thm:rh-doorcascade-weil-eq-reflection-form"]
theorem weil_eq_reflection_form {C : HodgeCore} (n : NatData C) {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ}
    (hg : IsWindow x g) (hM : poleMoment g = 0) :
    weilForm x g = -(C.B x (n.F x (C.U x g)) (C.U x g)) := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_weil_eq_reflection_form.solution

end

end RH.DoorCascade
