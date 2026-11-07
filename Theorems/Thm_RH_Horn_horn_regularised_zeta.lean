-- GENERATED statement from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.horn_regularised_zeta
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Horn_horn_regularised_zeta
import Definitions.Def_RH_Triangle_Horn
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- Under HornLimit, GeomLimit, ContIsScattering and AdmOK, for admissible h, disc_n h - log n · g0 h tends to Dc.disc h - g0 h · log(2π²) - Dc.par h + zetaPart h. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the continuous measure of PSL2(Z), the cancellation of the Gamma parts, and the regularised zeta limit pairing. -/
@[blueprint "thm:rh-horn-horn-regularised-zeta"]
theorem horn_regularised_zeta {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → TraceData} {Dc : TraceData}
    (hH : HornLimit adm Dn Dc) (hG : GeomLimit adm Dn Dc)
    (hCont : ContIsScattering adm Dc) (hOK : AdmOK adm) {h : ℝ → ℝ} (hadm : adm h) :
    Tendsto (fun n : ℕ => (Dn n).disc h - Real.log n * g0 h) atTop
      (𝓝 (Dc.disc h - g0 h * Real.log (2 * π ^ 2) - Dc.par h + zetaPart h)) := by p2m_exact_reverting @P2MW.S_RH_Horn_horn_regularised_zeta.solution

end

end RH.Horn
