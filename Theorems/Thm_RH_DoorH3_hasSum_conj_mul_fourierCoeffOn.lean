-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Fourier) :: RH.DoorH3.hasSum_conj_mul_fourierCoeffOn
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean; laid out at the pin as module Plans.Nov12.Fourier = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_hasSum_conj_mul_fourierCoeffOn
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorH3

noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate

/-- **Polarised Parseval on `(a, b]`.** For `f`, `g` square-integrable on `(a, b]`,
`Σ_k conj(f̂_k) ĝ_k = (b − a)⁻¹ ∫_a^b conj(f) g`. -/
@[blueprint "thm:rh-doorh3-hassum-conj-mul-fouriercoeffon"]
theorem hasSum_conj_mul_fourierCoeffOn {a b : ℝ} {f g : ℝ → ℂ} (hab : a < b)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc a b))) (hg : MemLp g 2 (volume.restrict (Set.Ioc a b))) :
    HasSum (fun i => conj (fourierCoeffOn hab f i) * fourierCoeffOn hab g i)
      ((b - a)⁻¹ • ∫ x in a..b, conj (f x) * g x) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_hasSum_conj_mul_fourierCoeffOn.solution

end

end RH.DoorH3
