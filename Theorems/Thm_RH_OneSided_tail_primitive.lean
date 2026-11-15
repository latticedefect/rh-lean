-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/TailPrimitive.lean@9bfff290 (lines 6-126; commit 9bfff290, the transform of a primitive (one Fubini step)) :: RH.OneSided.tail_primitive
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/TailPrimitive.lean; laid out at the pin as module Plans.Nov15.TailPrimitive = config preamble + lines 6-126 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_tail_primitive
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology

/-- **The Mellin transform of a primitive.** Proof path: the step from the Riesz reader of order `k` to order `k + 1` in the
one-sided door. -/
@[blueprint "thm:rh-onesided-tail-primitive"]
theorem tail_primitive (e : ℝ → ℝ) (he : Measurable e) (m : ℝ) (hm : 0 ≤ m)
    (hbd : ∀ t : ℝ, 1 ≤ t → |e t| ≤ t ^ m) (w : ℂ) (hw : m + 1 < w.re) :
    ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(w + 1)) * ((∫ t in (1 : ℝ)..x, e t : ℝ) : ℂ)
      = w⁻¹ * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-w) * ((e t : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_OneSided_tail_primitive.solution

end

end RH.OneSided
