-- GENERATED statement from intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean@cc91f7e (namespace RiemannHypothesis.PhotonFree, lines 129-218) :: RiemannHypothesis.PhotonFree.poleMoment_annihilatorOp_eq_zero
-- (intake copy intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean; laid out at the pin as module RHWindow.PhotonFree = config preamble + lines 129-218 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PhotonFree_poleMoment_annihilatorOp_eq_zero
import Definitions.Def_RH_Thesis_Annihilator
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.PhotonFree

open MeasureTheory
open RH.Thesis.Annihilator

/-- A root `¼ = (0 − ½)²` in the dressing kills the pole moment. -/
@[blueprint "thm:thesis-photonfree-polemoment-annihilatorop-eq-zero"]
theorem poleMoment_annihilatorOp_eq_zero {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {rs : List ℂ}
    (h : (1 / 4 : ℂ) ∈ rs) : poleMoment (annihilatorOp rs g) = 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_PhotonFree_poleMoment_annihilatorOp_eq_zero.solution

end RH.Thesis.PhotonFree
