-- GENERATED statement from intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean@301053b6 (whole file; commit 301053b6, the order-n elliptic term of a triangle group: ellipticKernel_limit (Parts A-C, canonical), its Fourier pair and image-sum forms (Parts D-E)) :: digamma_re_series
-- (intake copy intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean; laid out at the pin as module Plans.Nov02.EllipticLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_digamma_re_series
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- The series Σ_j r²/((j + 1/2)((j + 1/2)² + r²)) has sum Re ψ(1/2 + ir) + 2 log 2 + γ, with γ Euler's constant. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the limit of the order-n elliptic term of the trace formula for the (2,3,n) triangle group, the geometric-side limit input to the Horn limit. -/
@[blueprint "thm:digamma-re-series"]
lemma digamma_re_series (r : ℝ) :
    HasSum (fun j : ℕ => r^2 / (((j:ℝ) + 1/2) * (((j:ℝ) + 1/2)^2 + r^2)))
      ((Complex.digamma ((1/2 : ℂ) + r * Complex.I)).re + 2 * Real.log 2 + Real.eulerMascheroniConstant) := by p2m_exact_reverting @P2MW.S_digamma_re_series.solution

end
