-- GENERATED statement from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.rh_of_hornLimit
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Horn_rh_of_hornLimit
import Definitions.Def_RH_Triangle_Horn
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- From `HornLimit`, `PositivityDescends` and `HornBridge` one obtains Mathlib `RiemannHypothesis`. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the statement itself: the three hypotheses compose to photon-free positivity, which gives RH. -/
@[blueprint "thm:rh-horn-rh-of-hornlimit"]
theorem rh_of_hornLimit {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → TraceData} {Dc : TraceData}
    (hL : HornLimit adm Dn Dc) (hd : PositivityDescends adm Dn Dc) (hb : HornBridge adm Dc) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Horn_rh_of_hornLimit.solution

end

end RH.Horn
