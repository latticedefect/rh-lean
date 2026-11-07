-- GENERATED statement from intake/raw/plans_2026-11-03/companion/Companion.lean@eb55ab4f (whole file; commit eb55ab4f, the global companion Frobenius on doubled windows; canonical for the copies in FillM3M7 and WidenPrime) :: RH.Plans.Companion.companionUnitary_imp_mathlibRH
-- (intake copy intake/raw/plans_2026-11-03/companion/Companion.lean; laid out at the pin as module Plans.Nov03.Companion = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Companion_companionUnitary_imp_mathlibRH
import Definitions.Def_RH_Triangle_Companion
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- CompanionUnitary implies the Riemann Hypothesis. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) — window and pole-moment algebra for the companion-unitarity condition, which implies photon-free positivity and follows from photon-free positivity together with a Ramanujan bound and the Weil triangle inequality. -/
@[blueprint "thm:rh-companion-companionunitary-imp-mathlibrh"]
theorem companionUnitary_imp_mathlibRH (h : CompanionUnitary) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Companion_companionUnitary_imp_mathlibRH.solution

end

end RH.Companion
