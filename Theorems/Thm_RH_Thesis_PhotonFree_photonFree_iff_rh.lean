-- GENERATED statement from intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean@cc91f7e (namespace RiemannHypothesis.PhotonFree, lines 129-218) :: RiemannHypothesis.PhotonFree.photonFree_iff_rh
-- (intake copy intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean; laid out at the pin as module RHWindow.PhotonFree = config preamble + lines 129-218 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PhotonFree_photonFree_iff_rh
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.PhotonFree

open MeasureTheory

/-- **Photon-free positivity is exactly RH** — no payment hypothesis. Forward: the photon-free knife. Backward:
RH ⟹ Stability (the proved explicit formula), restricted to `poleMoment = 0`. -/
@[blueprint "thm:thesis-photonfree-photonfree-iff-rh"]
theorem photonFree_iff_rh : PhotonFreePositivity ↔ RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Thesis_PhotonFree_photonFree_iff_rh.solution

end RH.Thesis.PhotonFree
