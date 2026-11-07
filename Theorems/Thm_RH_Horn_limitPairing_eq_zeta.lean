-- GENERATED statement from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.limitPairing_eq_zeta
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Horn_limitPairing_eq_zeta
import Definitions.Def_RH_Triangle_Horn
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- If cont is the scattering term and adm is OK, then limitPairing Dc h = disc h - g0 h · log(2π²) - par h + zetaPart h for admissible h. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the continuous measure of PSL2(Z), the cancellation of the Gamma parts, and the regularised zeta limit pairing. -/
@[blueprint "thm:rh-horn-limitpairing-eq-zeta"]
theorem limitPairing_eq_zeta {adm : (ℝ → ℝ) → Prop} {Dc : TraceData}
    (hCont : ContIsScattering adm Dc) (hOK : AdmOK adm) {h : ℝ → ℝ} (hadm : adm h) :
    limitPairing Dc h = Dc.disc h - g0 h * Real.log (2 * π ^ 2) - Dc.par h + zetaPart h := by p2m_exact_reverting @P2MW.S_RH_Horn_limitPairing_eq_zeta.solution

end

end RH.Horn
