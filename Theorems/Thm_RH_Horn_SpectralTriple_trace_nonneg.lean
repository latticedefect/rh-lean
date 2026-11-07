-- GENERATED statement from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.SpectralTriple.trace_nonneg
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Horn_SpectralTriple_trace_nonneg
import Definitions.Def_RH_Triangle_Horn
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- If H ≥ 0 on s ≥ -1/4, then T.trace H ≥ 0. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the spectral triple of a compact orbifold, with trace of H as the sum of H(r_j²) over the eigenvalues and positivity of the triple. -/
@[blueprint "thm:rh-horn-spectraltriple-trace-nonneg"]
theorem SpectralTriple.trace_nonneg (T : SpectralTriple) {H : ℝ → ℝ} (hH : PosOnSpec H) : 0 ≤ T.trace H := by p2m_exact_reverting @P2MW.S_RH_Horn_SpectralTriple_trace_nonneg.solution

end

end RH.Horn
