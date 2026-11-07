-- GENERATED statement from intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean@5cdbf16b (whole file; commit 5cdbf16b, the non-hyperbolic kernel of every (p,q,r) triangle group: nh_geometric_limit, Bring/Klein/Bolza closed forms, Part 8 named structures (Parts 0 and S are verbatim copies that stay as unnoded helpers under RH.TriangleFamily)) :: RH.Plans.TriangleFamily.reDigammaHalf_bound
-- (intake copy intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean; laid out at the pin as module Plans.Nov03.TriangleFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TriangleFamily_reDigammaHalf_bound
import Definitions.Def_RH_Triangle_TriangleFamily
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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

/-- There is A ≥ 0 such that for every real r, |Re ψ(1/2 + ir)| ≤ A + 4π|r|. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the exact difference of the triangle-group and PSL2(Z) kernels and the integrated limit of the (2,3,n) geometric side against the PSL2(Z) cusp, the geometric-side limit input to the Horn limit. -/
@[blueprint "thm:rh-trianglefamily-redigammahalf-bound"]
lemma reDigammaHalf_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ, |reDigammaHalf r| ≤ A + 4 * π * |r| := by p2m_exact_reverting @P2MW.S_RH_TriangleFamily_reDigammaHalf_bound.solution

end

end RH.TriangleFamily
