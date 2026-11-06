-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.rh_of_curveTowerLimit
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_rh_of_curveTowerLimit
import Definitions.Def_RH_Tower_DoorCascade
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
open RH.Thesis RH.WeilCS
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- CurveTowerLimit (every photon-free window value weilForm x g is a limit of Hodge negatives) implies Mathlib's RiemannHypothesis, via the hub equivalence with photon-free positivity. Proof path: NEW ROUTE (not in ROUTES.md); factors through door RH.Hub.leaf_iff_photonFree / leaf_iff_mathlibRH — CurveTowerLimit -> Mathlib RH via the hub -/
@[blueprint "thm:rh-doorcascade-rh-of-curvetowerlimit"]
theorem rh_of_curveTowerLimit (h : CurveTowerLimit) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_rh_of_curveTowerLimit.solution

end

end RH.DoorCascade
