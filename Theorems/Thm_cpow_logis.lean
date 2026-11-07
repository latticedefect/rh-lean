-- GENERATED statement from intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean@301053b6 (whole file; commit 301053b6, the order-n elliptic term of a triangle group: ellipticKernel_limit (Parts A-C, canonical), its Fourier pair and image-sum forms (Parts D-E)) :: cpow_logis
-- (intake copy intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean; laid out at the pin as module Plans.Nov02.EllipticLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_cpow_logis
import Definitions.Def_RH_Triangle_EllipticLimit
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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

/-- For complex s and real r, (logis r)^(s−1) (1 − logis r)^(−s) · (logis r (1 − logis r)) = exp((2s − 1)πr) / (2 cosh(πr)). -/
@[blueprint "thm:cpow-logis"]
lemma cpow_logis (s : ℂ) (r : ℝ) :
    (((logis r:ℝ):ℂ)^(s-1) * (1 - ((logis r:ℝ):ℂ))^(-s)) * (((logis r * (1 - logis r)):ℝ):ℂ)
      = Complex.exp ((2*s-1)*π*r) / (2 * ((Real.cosh (π*r):ℝ):ℂ)) := by p2m_exact_reverting @P2MW.S_cpow_logis.solution

end
