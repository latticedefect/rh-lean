-- GENERATED statement from intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean@cc91f7e (namespace RiemannHypothesis.PhotonFree, lines 129-218) :: RiemannHypothesis.PhotonFree.exists_photonFree_window_neg
-- (intake copy intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean; laid out at the pin as module RHWindow.PhotonFree = config preamble + lines 129-218 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PhotonFree_exists_photonFree_window_neg
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.PhotonFree

open MeasureTheory
open RH.Thesis.Xi

/-- **The photon-free knife.** An off-line zero buys a window with zero pole moment and `W_x < 0`. -/
@[blueprint "thm:thesis-photonfree-exists-photonfree-window-neg"]
theorem exists_photonFree_window_neg (ρ₀ : ℂ) (hξ : xi ρ₀ = 0) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0) :
    ∃ x : ℝ, 1 < x ∧ ∃ G : ℝ → ℝ, IsWindow x G ∧ poleMoment G = 0 ∧ weilForm x G < 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_PhotonFree_exists_photonFree_window_neg.solution

end RH.Thesis.PhotonFree
