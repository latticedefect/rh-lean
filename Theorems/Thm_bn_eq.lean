-- GENERATED statement from intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean@301053b6 (whole file; commit 301053b6, the order-n elliptic term of a triangle group: ellipticKernel_limit (Parts A-C, canonical), its Fourier pair and image-sum forms (Parts D-E)) :: bn_eq
-- (intake copy intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean; laid out at the pin as module Plans.Nov02.EllipticLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_bn_eq
import Definitions.Def_RH_Triangle_EllipticLimit
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Defs.Filter

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- For n ≥ 1, (1/n) Σ_{0<k<n} sinh(r πk/n) sinh(r(π − πk/n)) / sin(πk/n) = (1/n) Σ_{k<n} hh r (π (k+1)/n) − (1/n) hh r π. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the limit of the order-n elliptic term of the trace formula for the (2,3,n) triangle group, the geometric-side limit input to the Horn limit. -/
@[blueprint "thm:bn-eq"]
lemma bn_eq (r : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (1 / (n:ℝ)) * ∑ k ∈ Finset.Ioo 0 n,
        Real.sinh (r*(π*k/n)) * Real.sinh (r*(π - π*k/n)) / sin (π*k/n)
      = (1 / (n:ℝ)) * ∑ k ∈ Finset.range n, hh r (π * (((k:ℝ) + 1) / n)) - (1 / (n:ℝ)) * hh r π := by p2m_exact_reverting @P2MW.S_bn_eq.solution

end
