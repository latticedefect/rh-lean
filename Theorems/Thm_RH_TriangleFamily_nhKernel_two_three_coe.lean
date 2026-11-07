-- GENERATED statement from intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean@5cdbf16b (whole file; commit 5cdbf16b, the non-hyperbolic kernel of every (p,q,r) triangle group: nh_geometric_limit, Bring/Klein/Bolza closed forms, Part 8 named structures (Parts 0 and S are verbatim copies that stay as unnoded helpers under RH.TriangleFamily)) :: RH.Plans.TriangleFamily.nhKernel_two_three_coe
-- (intake copy intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean; laid out at the pin as module Plans.Nov03.TriangleFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TriangleFamily_nhKernel_two_three_coe
import Definitions.Def_RH_Triangle_TriangleFamily
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- nhKernel 2 3 n r = triKernel n r for every natural n and real r. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the non-hyperbolic kernel of every (p,q) triangle group, with the corner terms cancelling between (p,q,n) and (p,q,∞), giving the geometric-side limit input to the Horn limit. -/
@[blueprint "thm:rh-trianglefamily-nhkernel-two-three-coe"]
lemma nhKernel_two_three_coe (n : ℕ) (r : ℝ) : nhKernel 2 3 (n : ℕ∞) r = triKernel n r := by p2m_exact_reverting @P2MW.S_RH_TriangleFamily_nhKernel_two_three_coe.solution

end

end RH.TriangleFamily
