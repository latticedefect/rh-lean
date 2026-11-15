-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Fourier) :: RH.DoorH3.hasSum_convStar_self
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean; laid out at the pin as module Plans.Nov12.Fourier = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_hasSum_convStar_self
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorH3

noncomputable section
open MeasureTheory Complex RH.ConnesVS RH.ConnesVSQuad
open scoped ComplexConjugate

/-- **The autocorrelation of `f` on `[0, L]` in the basis of period `2L`.** For `f` bounded, a.e.-strongly measurable
and vanishing off `[0, L]`, and `0 ≤ y ≤ L`: `(f* ∗ f)(y) = 2L Σ_k exp(πiky/L) ‖f̂_k‖²`, `f̂_k` the Fourier coefficients of
`f` on `(0, 2L]`. -/
@[blueprint "thm:rh-doorh3-hassum-convstar-self"]
theorem hasSum_convStar_self {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) {f : ℝ → ℂ}
    (hm : AEStronglyMeasurable f volume) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (hf : ∀ x, x ∉ Set.Icc 0 L → f x = 0) :
    HasSum (fun k : ℤ => Complex.exp (2 * Real.pi * Complex.I * k * y / (2 * L)) *
        ((‖fourierCoeffOn (by linarith : (0:ℝ) < 2 * L) f k‖ ^ 2 : ℝ) : ℂ))
      ((2 * L)⁻¹ * convStar f f y) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_hasSum_convStar_self.solution

end

end RH.DoorH3
