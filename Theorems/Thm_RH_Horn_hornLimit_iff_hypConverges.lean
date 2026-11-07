-- GENERATED statement from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.hornLimit_iff_hypConverges
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Horn_hornLimit_iff_hypConverges
import Definitions.Def_RH_Triangle_Horn
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- Given compactness of each `Dn n`, the trace formulas for all `Dn n` and `Dc`, and integrability, `HornLimit adm Dn Dc ↔ HypConverges adm Dn Dc`. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the trace data and trace formula as hypotheses, the exact ladder identity, and the equivalence of HornLimit with convergence of the hyperbolic terms. -/
@[blueprint "thm:rh-horn-hornlimit-iff-hypconverges"]
theorem hornLimit_iff_hypConverges {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → TraceData} {Dc : TraceData}
    (hc : ∀ n, (Dn n).IsCompact) (htn : ∀ n, (Dn n).Trace adm) (htc : Dc.Trace adm)
    (hI : GeomIntegrable adm Dn Dc) :
    HornLimit adm Dn Dc ↔ HypConverges adm Dn Dc := by p2m_exact_reverting @P2MW.S_RH_Horn_hornLimit_iff_hypConverges.solution

end

end RH.Horn
