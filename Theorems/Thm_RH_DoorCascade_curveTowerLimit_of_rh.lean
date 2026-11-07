-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.curveTowerLimit_of_rh
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_curveTowerLimit_of_rh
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

/-- RiemannHypothesis implies CurveTowerLimit: photon-free positivity gives weilForm x g >= 0, so the constant sequence weilForm x g consists of Hodge negatives (isHodgeNeg_of_nonneg) and converges to itself. Proof path: rh_of_curveTowerLimit (CurveTowerLimit implies RH) — the converse implication: RH gives the curve-tower limit statement, so the two are equivalent. -/
@[blueprint "thm:rh-doorcascade-curvetowerlimit-of-rh"]
theorem curveTowerLimit_of_rh (h : _root_.RiemannHypothesis) : CurveTowerLimit := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_curveTowerLimit_of_rh.solution

end

end RH.DoorCascade
