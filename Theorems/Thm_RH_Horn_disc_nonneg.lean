-- GENERATED statement from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.disc_nonneg
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Horn_disc_nonneg
import Definitions.Def_RH_Triangle_Horn
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- If D.disc is the trace pairing of the spectral triple T and H is a positive test function, then D.disc (hOf H) ≥ 0. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the positivity estimates, with the log n pile-up absorbing the sign, and the equivalence of HornPositivity with positivity of the zeta form on Re s = 1. -/
@[blueprint "thm:rh-horn-disc-nonneg"]
theorem disc_nonneg {adm : (ℝ → ℝ) → Prop} {D : TraceData} {T : SpectralTriple}
    (hS : D.IsSpectrum adm T) {H : ℝ → ℝ} (hH : PosTest adm H) : 0 ≤ D.disc (hOf H) := by p2m_exact_reverting @P2MW.S_RH_Horn_disc_nonneg.solution

end

end RH.Horn
