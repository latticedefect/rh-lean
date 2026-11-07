-- GENERATED statement from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.hornPositivity_iff_zeta_form
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Horn_hornPositivity_iff_zeta_form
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

/-- Given ContIsScattering and AdmOK, HornPositivity holds iff for every positive test function H, g0(hOf H)·log(2π²) + par(hOf H) ≤ disc(hOf H) + zetaPart(hOf H). Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the positivity estimates, with the log n pile-up absorbing the sign, and the equivalence of HornPositivity with positivity of the zeta form on Re s = 1. -/
@[blueprint "thm:rh-horn-hornpositivity-iff-zeta-form"]
theorem hornPositivity_iff_zeta_form {adm : (ℝ → ℝ) → Prop} {Dc : TraceData}
    (hCont : ContIsScattering adm Dc) (hOK : AdmOK adm) :
    HornPositivity adm Dc ↔ ∀ H, PosTest adm H →
      g0 (hOf H) * Real.log (2 * π ^ 2) + Dc.par (hOf H) ≤ Dc.disc (hOf H) + zetaPart (hOf H) := by p2m_exact_reverting @P2MW.S_RH_Horn_hornPositivity_iff_zeta_form.solution

end

end RH.Horn
