-- GENERATED statement from intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean@301053b6 (whole file; commit 301053b6, the order-n elliptic term of a triangle group: ellipticKernel_limit (Parts A-C, canonical), its Fourier pair and image-sum forms (Parts D-E)) :: sech_fourier
-- (intake copy intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean; laid out at the pin as module Plans.Nov02.EllipticLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_sech_fourier
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- If |Re ω| < π, then r ↦ exp(ωr)/cosh(πr) is integrable and ∫ exp(ωr)/cosh(πr) dr = 1/cos(ω/2). -/
@[blueprint "thm:sech-fourier"]
lemma sech_fourier (ω : ℂ) (hω : |ω.re| < π) :
    Integrable (fun r : ℝ => Complex.exp (ω * r) / ((Real.cosh (π*r) : ℝ) : ℂ)) ∧
    ∫ r : ℝ, Complex.exp (ω * r) / ((Real.cosh (π*r) : ℝ) : ℂ) = 1 / Complex.cos (ω / 2) := by p2m_exact_reverting @P2MW.S_sech_fourier.solution

end
