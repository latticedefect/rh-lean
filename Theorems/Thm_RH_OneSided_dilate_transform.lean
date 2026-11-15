-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/DilationAverage.lean@94422a6c (lines 5-107; commit 94422a6c, the transform of a dilated reader) :: RH.OneSided.dilate_transform
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/DilationAverage.lean; laid out at the pin as module Plans.Nov15.DilationAverage = config preamble + lines 5-107 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_dilate_transform
import Definitions.Def_DilationAverage
import Definitions.Def_RieszReader
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- **The transform of one dilate of the sharp error.** For `1 < u < 2` and `Re s > 3`:
`∫₁^∞ x^(−(s+1)) err0(x u) dx = u^s ∫₁^∞ v^(−(s+1)) err0(v) dv + (u^s − 1)/s`.
Proof path: the Mellin transform of a dilation average of the sharp error, one dilate at a time. -/
@[blueprint "thm:rh-onesided-dilate-transform"]
theorem dilate_transform {u : ℝ} (hu1 : 1 < u) (hu2 : u < 2) {s : ℂ} (hs : 3 < s.re) :
    ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(s + 1)) * ((err0 (x * u) : ℝ) : ℂ)
      = (u : ℂ) ^ s * (∫ v in Ioi (1 : ℝ), gfun s v) + ((u : ℂ) ^ s - 1) / s := by p2m_exact_reverting @P2MW.S_RH_OneSided_dilate_transform.solution

end

end RH.OneSided
