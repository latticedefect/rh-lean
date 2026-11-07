-- GENERATED statement from intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean@301053b6 (whole file; commit 301053b6, the order-n elliptic term of a triangle group: ellipticKernel_limit (Parts A-C, canonical), its Fourier pair and image-sum forms (Parts D-E)) :: cot_sub_inv_bound
-- (intake copy intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean; laid out at the pin as module Plans.Nov02.EllipticLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_cot_sub_inv_bound
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- For 0 < x ≤ 1, |cos x / sin x − 1/x| ≤ 2x/3. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the limit of the order-n elliptic term of the trace formula for the (2,3,n) triangle group, the geometric-side limit input to the Horn limit. -/
@[blueprint "thm:cot-sub-inv-bound"]
lemma cot_sub_inv_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |cos x / sin x - 1 / x| ≤ 2 * x / 3 := by p2m_exact_reverting @P2MW.S_cot_sub_inv_bound.solution

end
