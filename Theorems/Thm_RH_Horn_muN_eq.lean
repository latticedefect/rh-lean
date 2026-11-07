-- GENERATED statement from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.muN_eq
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Horn_muN_eq
import Definitions.Def_RH_Triangle_Horn
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- If every Dn n is compact, all trace formulas hold for adm, and the geometric terms are integrable, then for admissible h, muN n h = disc h + cont h + (hyp_n h - hyp_∞ h). Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the trace data and trace formula as hypotheses, the exact ladder identity, and the equivalence of HornLimit with convergence of the hyperbolic terms. -/
@[blueprint "thm:rh-horn-mun-eq"]
theorem muN_eq {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → TraceData} {Dc : TraceData}
    (hc : ∀ n, (Dn n).IsCompact) (htn : ∀ n, (Dn n).Trace adm) (htc : Dc.Trace adm)
    (hI : GeomIntegrable adm Dn Dc) {h : ℝ → ℝ} (hadm : adm h) (n : ℕ) :
    muN Dn Dc n h = Dc.disc h + Dc.cont h + ((Dn n).hyp h - Dc.hyp h) := by p2m_exact_reverting @P2MW.S_RH_Horn_muN_eq.solution

end

end RH.Horn
