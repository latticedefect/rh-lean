-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Gaps) :: RH.ConnesVSQuad.ftOn01_eq_ftl2
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean; laid out at the pin as module Plans.Nov08.ConnesQuadGaps = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_ftOn01_eq_ftl2
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open Filter Topology Complex Matrix
open RH.ConnesVS
open MeasureTheory AddCircle

/-- For `g ∈ L²(0, 1]` whose Fourier coefficients `∫₀¹ g(t) e^{-2πikt} dt` are the real numbers `ξ_k`,
the Fourier transform `∫₀¹ g(t) e^{-izt} dt` equals the series transform `ftl2 ξ z` at every
`z ∉ 2πℤ`. This identifies the transform of `RH.ConnesVS.theorem_6_1` with the Fourier transform of
the paper's eigenfunction in `L²[0, 1]`. -/
@[blueprint "thm:rh-connesvsquad-fton01-eq-ftl2"]
theorem ftOn01_eq_ftl2 (g : ℝ → ℂ) (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 1))) (ξ : ℤ → ℝ)
    (hcoef : ∀ k, fourierCoeffOn zero_lt_one g k = ξ k) (z : ℂ)
    (hz : ∀ k : ℤ, z ≠ 2 * Real.pi * k) :
    ftOn01 g z = ftl2 ξ z := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_ftOn01_eq_ftl2.solution

end

end RH.ConnesVSQuad
