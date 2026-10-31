-- GENERATED definitions from intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean@cc91f7e (namespace RiemannHypothesis.PhotonFree, lines 129-218) :: RiemannHypothesis.PhotonFree.PhotonFreePositivity
-- (intake copy intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean; laid out at the pin as module RHWindow.PhotonFree = config preamble + lines 129-218 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.PhotonFree

open MeasureTheory

/-- Photon-free positivity: `W_x ≥ 0` on every window with zero pole moment. -/
def PhotonFreePositivity : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g

end RH.Thesis.PhotonFree
