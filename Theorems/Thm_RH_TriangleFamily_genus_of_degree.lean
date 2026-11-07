-- GENERATED statement from intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean@5cdbf16b (whole file; commit 5cdbf16b, the non-hyperbolic kernel of every (p,q,r) triangle group: nh_geometric_limit, Bring/Klein/Bolza closed forms, Part 8 named structures (Parts 0 and S are verbatim copies that stay as unnoded helpers under RH.TriangleFamily)) :: RH.Plans.TriangleFamily.genus_of_degree
-- (intake copy intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean; laid out at the pin as module Plans.Nov03.TriangleFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TriangleFamily_genus_of_degree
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

/-- If d · groupArea p q s = surfaceArea g, then d · (1 − 1/p − 1/q − 1/s) = 2g − 2, with reciprocal orders given by invOrd. -/
@[blueprint "thm:rh-trianglefamily-genus-of-degree"]
theorem genus_of_degree (p q s : ℕ∞) (d : ℝ) (g : ℕ) (h : d * groupArea p q s = surfaceArea g) :
    d * (1 - invOrd p - invOrd q - invOrd s) = 2 * (g : ℝ) - 2 := by p2m_exact_reverting @P2MW.S_RH_TriangleFamily_genus_of_degree.solution

end

end RH.TriangleFamily
