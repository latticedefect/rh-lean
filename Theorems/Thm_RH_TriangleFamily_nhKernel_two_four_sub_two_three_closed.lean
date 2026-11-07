-- GENERATED statement from intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean@5cdbf16b (whole file; commit 5cdbf16b, the non-hyperbolic kernel of every (p,q,r) triangle group: nh_geometric_limit, Bring/Klein/Bolza closed forms, Part 8 named structures (Parts 0 and S are verbatim copies that stay as unnoded helpers under RH.TriangleFamily)) :: RH.Plans.TriangleFamily.nhKernel_two_four_sub_two_three_closed
-- (intake copy intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean; laid out at the pin as module Plans.Nov03.TriangleFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TriangleFamily_nhKernel_two_four_sub_two_three_closed
import Definitions.Def_RH_Triangle_TriangleFamily
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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

/-- For every s in ℕ∞ and real r, nhKernel 2 4 s r − nhKernel 2 3 s r = (r tanh(πr))/24 + ((cosh(πr/2)/(4√2) + 1/16) − cosh(πr/3)/(3√3)) / cosh(πr). -/
@[blueprint "thm:rh-trianglefamily-nhkernel-two-four-sub-two-three-closed"]
theorem nhKernel_two_four_sub_two_three_closed (s : ℕ∞) (r : ℝ) :
    nhKernel 2 4 s r - nhKernel 2 3 s r
      = (r * Real.tanh (π * r)) / 24
        + ((Real.cosh (π * r / 2) / (4 * √2) + 1 / 16) - Real.cosh (π * r / 3) / (3 * √3)) / Real.cosh (π * r) := by p2m_exact_reverting @P2MW.S_RH_TriangleFamily_nhKernel_two_four_sub_two_three_closed.solution

end

end RH.TriangleFamily
