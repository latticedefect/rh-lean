-- GENERATED statement from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.pileup_lower_bound
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Horn_pileup_lower_bound
import Definitions.Def_RH_Triangle_Horn
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- Under positive triples at every level, HornLimit, GeomLimit, a positive test function H and ε > 0, eventually -(log n · g0 (hOf H)) < limitPairing Dc (hOf H) + ε. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the positivity estimates, with the log n pile-up absorbing the sign, and the equivalence of HornPositivity with positivity of the zeta form on Re s = 1. -/
@[blueprint "thm:rh-horn-pileup-lower-bound"]
theorem pileup_lower_bound {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → TraceData} {Dc : TraceData}
    {Tn : ℕ → SpectralTriple} (hS : ∀ n, (Dn n).IsSpectrum adm (Tn n))
    (hH : HornLimit adm Dn Dc) (hG : GeomLimit adm Dn Dc) {H : ℝ → ℝ} (hP : PosTest adm H)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -(Real.log n * g0 (hOf H)) < limitPairing Dc (hOf H) + ε := by p2m_exact_reverting @P2MW.S_RH_Horn_pileup_lower_bound.solution

end

end RH.Horn
