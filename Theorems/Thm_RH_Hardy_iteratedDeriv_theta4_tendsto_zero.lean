-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.iteratedDeriv_theta4_tendsto_zero
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_iteratedDeriv_theta4_tendsto_zero
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Hardy

section
open Complex Filter Topology Real

/-- **Every derivative of `Θ₄` vanishes at the cusp** (Hardy step 1 complete): Cauchy's estimate on the disc of radius
`δ/2` around `iδ`, where the flip bound makes `Θ₄` exponentially small. -/
@[blueprint "thm:rh-hardy-iteratedderiv-theta4-tendsto-zero"]
theorem iteratedDeriv_theta4_tendsto_zero (k : ℕ) :
    Tendsto (fun δ : ℝ => ‖iteratedDeriv k (jacobiTheta₂ (1 / 2)) (I * δ)‖) (𝓝[>] 0) (𝓝 0) := by p2m_exact_reverting @P2MW.S_RH_Hardy_iteratedDeriv_theta4_tendsto_zero.solution

end

end RH.Hardy
