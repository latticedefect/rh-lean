-- GENERATED statement from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.digamma_line_shift
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Horn_digamma_line_shift
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Data.Complex.Basic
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

/-- For real `r`, `digamma (1/2 + r i) = digamma (1/4 + ((2r - i/2)/2) i)`. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the limit pairing expressed as the archimedean term minus the Lefschetz term of Weil's form, given that the zeta part is a prime sum. -/
@[blueprint "thm:rh-horn-digamma-line-shift"]
theorem digamma_line_shift (r : ℝ) :
    Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)
      = Complex.digamma ((1 / 4 : ℂ) + (((2 * r : ℝ) : ℂ) - Complex.I / 2) / 2 * Complex.I) := by p2m_exact_reverting @P2MW.S_RH_Horn_digamma_line_shift.solution

end

end RH.Horn
