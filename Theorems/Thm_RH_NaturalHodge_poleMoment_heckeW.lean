-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean@8931fbe1 (whole file except the chunks of the pasted duplicates (config spans); commit 8931fbe1, the natural Hodge realisation and the level-167 finite model) :: RH.Plans.NaturalHodge.poleMoment_heckeW
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean; laid out at the pin as module Plans.Nov02.NaturalHodge = config preamble + lines 1-257, 261-907 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodge_poleMoment_heckeW
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.NaturalHodge

section
open RH.Thesis MeasureTheory

/-- **The photon eigenvalue of the Hecke operator is `p + 1 = sigma_1(p)`** (the Ward convention: the sealed
`BrandtTower.photon_eigen` gives `T n *ᵥ photon = sigma_1(n) • photon`). On a window, the pole moment `M_0` is multiplied by
`p + 1`. In particular `heckeW` preserves photon-free windows. -/
@[blueprint "thm:rh-naturalhodge-polemoment-heckew"]
theorem poleMoment_heckeW {x : ℝ} {g : ℝ → ℝ} (p : ℕ) (hp : 0 < p) (hg : IsWindow x g) :
    poleMoment (heckeW p g) = ((p : ℝ) + 1) * poleMoment g := by p2m_exact_reverting @P2MW.S_RH_NaturalHodge_poleMoment_heckeW.solution

end

end RH.NaturalHodge
