-- GENERATED statement from intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean@5cdbf16b (whole file; commit 5cdbf16b, the non-hyperbolic kernel of every (p,q,r) triangle group: nh_geometric_limit, Bring/Klein/Bolza closed forms, Part 8 named structures (Parts 0 and S are verbatim copies that stay as unnoded helpers under RH.TriangleFamily)) :: RH.Plans.TriangleFamily.ellipticTerm_eq
-- (intake copy intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean; laid out at the pin as module Plans.Nov03.TriangleFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TriangleFamily_ellipticTerm_eq
import Definitions.Def_RH_Triangle_TriangleFamily
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Defs.Filter

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- For every m and real r, ellipticTerm m r equals (Σ_{0<k<m} cosh((π − 2πk/m) r) / (4 m sin(πk/m))) / cosh(πr). Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the exact difference of the triangle-group and PSL2(Z) kernels and the integrated limit of the (2,3,n) geometric side against the PSL2(Z) cusp, the geometric-side limit input to the Horn limit. -/
@[blueprint "thm:rh-trianglefamily-ellipticterm-eq"]
lemma ellipticTerm_eq (m : ℕ) (r : ℝ) :
    ellipticTerm m r
      = (∑ k ∈ Finset.Ioo 0 m, Real.cosh ((π - 2 * π * k / m) * r) / (4 * m * Real.sin (π * k / m)))
          / Real.cosh (π * r) := by p2m_exact_reverting @P2MW.S_RH_TriangleFamily_ellipticTerm_eq.solution

end

end RH.TriangleFamily
