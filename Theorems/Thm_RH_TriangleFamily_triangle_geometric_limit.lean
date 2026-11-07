-- GENERATED statement from intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean@5cdbf16b (whole file; commit 5cdbf16b, the non-hyperbolic kernel of every (p,q,r) triangle group: nh_geometric_limit, Bring/Klein/Bolza closed forms, Part 8 named structures (Parts 0 and S are verbatim copies that stay as unnoded helpers under RH.TriangleFamily)) :: RH.Plans.TriangleFamily.triangle_geometric_limit
-- (intake copy intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean; laid out at the pin as module Plans.Nov03.TriangleFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TriangleFamily_triangle_geometric_limit
import Definitions.Def_RH_Triangle_TriangleFamily
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- If h and r·h(r) are integrable, then ∫ h(triKernel n − pslKernel) − (log n/(2π)) ∫ h tends, as n goes to infinity, to ∫ h(r) · (−(Re ψ(1/2 + ir) + log 2π)/(2π)) dr. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the exact difference of the triangle-group and PSL2(Z) kernels and the integrated limit of the (2,3,n) geometric side against the PSL2(Z) cusp, the geometric-side limit input to the Horn limit. -/
@[blueprint "thm:rh-trianglefamily-triangle-geometric-limit"]
theorem triangle_geometric_limit (h : ℝ → ℝ) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r)) :
    Tendsto (fun n : ℕ => (∫ r, h r * (triKernel n r - pslKernel r)) - (Real.log n / (2 * π)) * ∫ r, h r)
      atTop
      (𝓝 (∫ r, h r * (-((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / (2 * π)))) := by p2m_exact_reverting @P2MW.S_RH_TriangleFamily_triangle_geometric_limit.solution

end

end RH.TriangleFamily
