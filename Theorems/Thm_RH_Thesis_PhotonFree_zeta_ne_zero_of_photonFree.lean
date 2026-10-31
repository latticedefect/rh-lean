-- GENERATED statement from intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean@cc91f7e (namespace RiemannHypothesis.PhotonFree, lines 129-218) :: RiemannHypothesis.PhotonFree.zeta_ne_zero_of_photonFree
-- (intake copy intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean; laid out at the pin as module RHWindow.PhotonFree = config preamble + lines 129-218 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PhotonFree_zeta_ne_zero_of_photonFree
import Definitions.Def_RH_Thesis_PhotonFree
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Thesis.PhotonFree

open MeasureTheory

/-- **The leaf from photon-free positivity alone** (`RH.zeta_ne_zero_of_half_lt_re`'s statement). -/
@[blueprint "thm:thesis-photonfree-zeta-ne-zero-of-photonfree"]
theorem zeta_ne_zero_of_photonFree (h : PhotonFreePositivity) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_PhotonFree_zeta_ne_zero_of_photonFree.solution

end RH.Thesis.PhotonFree
