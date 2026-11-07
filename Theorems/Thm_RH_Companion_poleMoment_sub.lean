-- GENERATED statement from intake/raw/plans_2026-11-03/companion/Companion.lean@eb55ab4f (whole file; commit eb55ab4f, the global companion Frobenius on doubled windows; canonical for the copies in FillM3M7 and WidenPrime) :: RH.Plans.Companion.poleMoment_sub
-- (intake copy intake/raw/plans_2026-11-03/companion/Companion.lean; laid out at the pin as module Plans.Nov03.Companion = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Companion_poleMoment_sub
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis

/-- For windows a and b, poleMoment (a − b) = poleMoment a − poleMoment b. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) — window and pole-moment algebra for the companion-unitarity condition, which implies photon-free positivity and follows from photon-free positivity together with a Ramanujan bound and the Weil triangle inequality. -/
@[blueprint "thm:rh-companion-polemoment-sub"]
theorem poleMoment_sub {y : ℝ} {a b : ℝ → ℝ} (ha : IsWindow y a) (hb : IsWindow y b) :
    poleMoment (a - b) = poleMoment a - poleMoment b := by p2m_exact_reverting @P2MW.S_RH_Companion_poleMoment_sub.solution

end

end RH.Companion
