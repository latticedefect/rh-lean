-- GENERATED statement from intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean@5cdbf16b (whole file; commit 5cdbf16b, the non-hyperbolic kernel of every (p,q,r) triangle group: nh_geometric_limit, Bring/Klein/Bolza closed forms, Part 8 named structures (Parts 0 and S are verbatim copies that stay as unnoded helpers under RH.TriangleFamily)) :: RH.Plans.TriangleFamily.nhKernel_bolza
-- (intake copy intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean; laid out at the pin as module Plans.Nov03.TriangleFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TriangleFamily_nhKernel_bolza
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

/-- Bolza curve, (2,3,8): nhKernel 2 3 8 r = (r tanh(πr))/48 + (1/8 + cosh(πr/3)/(3√3) + (cosh(3πr/4)/sin(π/8) + √2 cosh(πr/2) + cosh(πr/4)/sin(3π/8) + 1/2)/16) / cosh(πr). -/
@[blueprint "thm:rh-trianglefamily-nhkernel-bolza"]
theorem nhKernel_bolza (r : ℝ) :
    nhKernel 2 3 8 r = (r * Real.tanh (π * r)) / 48
      + (1 / 8 + Real.cosh (π * r / 3) / (3 * √3)
          + (Real.cosh (3 * π * r / 4) / Real.sin (π / 8) + √2 * Real.cosh (π * r / 2)
              + Real.cosh (π * r / 4) / Real.sin (3 * π / 8) + 1 / 2) / 16)
        / Real.cosh (π * r) := by p2m_exact_reverting @P2MW.S_RH_TriangleFamily_nhKernel_bolza.solution

end

end RH.TriangleFamily
