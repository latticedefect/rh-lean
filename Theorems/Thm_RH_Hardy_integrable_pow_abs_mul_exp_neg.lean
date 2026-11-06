-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.integrable_pow_abs_mul_exp_neg
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_integrable_pow_abs_mul_exp_neg
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Hardy

section
open Complex Filter Topology Real
open scoped FourierTransform

/-- `|ξ|^m e^{−a|ξ|}` is integrable. -/
@[blueprint "thm:rh-hardy-integrable-pow-abs-mul-exp-neg"]
theorem integrable_pow_abs_mul_exp_neg {a : ℝ} (ha : 0 < a) (m : ℕ) :
    MeasureTheory.Integrable fun ξ : ℝ => |ξ| ^ m * Real.exp (-a * |ξ|) := by p2m_exact_reverting @P2MW.S_RH_Hardy_integrable_pow_abs_mul_exp_neg.solution

end

end RH.Hardy
