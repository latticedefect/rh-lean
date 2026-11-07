-- GENERATED statement from intake/raw/plans_2026-11-03/companion/Companion.lean@eb55ab4f (whole file; commit eb55ab4f, the global companion Frobenius on doubled windows; canonical for the copies in FillM3M7 and WidenPrime) :: RH.Plans.Companion.companionUnitary_of
-- (intake copy intake/raw/plans_2026-11-03/companion/Companion.lean; laid out at the pin as module Plans.Nov03.Companion = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Companion_companionUnitary_of
import Definitions.Def_RH_Triangle_Companion
import Definitions.Def_RH_Thesis_PhotonFree
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- PhotonFreePositivity, RamanujanBound and WeilTriangle together imply CompanionUnitary. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) — photon-free positivity together with the Ramanujan bound and the Weil triangle inequality implies companion unitarity. -/
@[blueprint "thm:rh-companion-companionunitary-of"]
theorem companionUnitary_of (hPF : RH.Thesis.PhotonFree.PhotonFreePositivity) (hR : RamanujanBound)
    (hT : WeilTriangle) : CompanionUnitary := by p2m_exact_reverting @P2MW.S_RH_Companion_companionUnitary_of.solution

end

end RH.Companion
