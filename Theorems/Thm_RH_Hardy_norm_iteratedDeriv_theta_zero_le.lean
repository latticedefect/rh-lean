-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.norm_iteratedDeriv_theta_zero_le
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_norm_iteratedDeriv_theta_zero_le
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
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
open scoped FourierTransform

/-- Far up the half-plane the θ-derivatives decay like `e^{−π Im τ}`: for `j ≥ 1`, `0 < c ≤ Im τ`,
`‖θ^{(j)}(0, τ)‖ ≤ e^{−π(Im τ − c/2)} Σ_n (πn²)^j e^{−πn² c/2}`. -/
@[blueprint "thm:rh-hardy-norm-iteratedderiv-theta-zero-le"]
theorem norm_iteratedDeriv_theta_zero_le {j : ℕ} (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) {τ : ℂ} (hs : c ≤ τ.im) :
    ‖iteratedDeriv j (jacobiTheta₂ 0) τ‖ ≤
      Real.exp (-π * (τ.im - c / 2)) * ∑' n : ℤ, (π * (n : ℝ) ^ 2) ^ j * Real.exp (-π * (n : ℝ) ^ 2 * (c / 2)) := by p2m_exact_reverting @P2MW.S_RH_Hardy_norm_iteratedDeriv_theta_zero_le.solution

end

end RH.Hardy
