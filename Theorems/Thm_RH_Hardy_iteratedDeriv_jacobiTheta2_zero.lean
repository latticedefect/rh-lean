-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.iteratedDeriv_jacobiTheta2_zero
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_iteratedDeriv_jacobiTheta2_zero
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Hardy

section
open Complex Filter Topology Real

/-- **The θ-derivative series**: `θ^{(k)}(0, τ) = Σ_n (π i n²)^k e^{π i n² τ}` on the upper half-plane. -/
@[blueprint "thm:rh-hardy-iteratedderiv-jacobitheta2-zero"]
theorem iteratedDeriv_jacobiTheta2_zero (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ => (π * I * (n : ℂ) ^ 2) ^ k * jacobiTheta₂_term n 0 τ)
      (iteratedDeriv k (jacobiTheta₂ 0) τ) := by p2m_exact_reverting @P2MW.S_RH_Hardy_iteratedDeriv_jacobiTheta2_zero.solution

end

end RH.Hardy
