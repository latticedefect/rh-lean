-- GENERATED statement from intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean@301053b6 (whole file; commit 301053b6, the order-n elliptic term of a triangle group: ellipticKernel_limit (Parts A-C, canonical), its Fourier pair and image-sum forms (Parts D-E)) :: cosh_sub_cos_eq
-- (intake copy intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean; laid out at the pin as module Plans.Nov02.EllipticLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_cosh_sub_cos_eq
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- cosh x − cos φ = 2 ‖sinh((x + iφ)/2)‖² for real x, φ. -/
@[blueprint "thm:cosh-sub-cos-eq"]
lemma cosh_sub_cos_eq (x φ : ℝ) :
    Real.cosh x - Real.cos φ = 2 * ‖Complex.sinh (((x:ℂ) + (φ:ℂ) * Complex.I) / 2)‖ ^ 2 := by p2m_exact_reverting @P2MW.S_cosh_sub_cos_eq.solution

end
