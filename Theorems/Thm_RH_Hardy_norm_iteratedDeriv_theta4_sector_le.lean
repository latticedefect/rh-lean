-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.norm_iteratedDeriv_theta4_sector_le
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_norm_iteratedDeriv_theta4_sector_le
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Factorial.Basic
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

/-- **Cusp vanishing in a sector** (the approach of Φ's edge): for `τ` with `0 < Im τ ≤ 2/25` and `‖τ‖ ≤ 2 Im τ`,
`‖Θ₄^{(k)}(τ)‖ ≤ k! C₀ (Im τ/2)^{−½−k} e^{−π/(50 Im τ)}`. -/
@[blueprint "thm:rh-hardy-norm-iteratedderiv-theta4-sector-le"]
theorem norm_iteratedDeriv_theta4_sector_le (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) (hsmall : τ.im ≤ 2 / 25)
    (hsec : ‖τ‖ ≤ 2 * τ.im) :
    ‖iteratedDeriv k (jacobiTheta₂ (1 / 2)) τ‖ ≤
      k.factorial * ((τ.im / 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 50) * (1 / τ.im)) *
        ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖) / (τ.im / 2) ^ k := by p2m_exact_reverting @P2MW.S_RH_Hardy_norm_iteratedDeriv_theta4_sector_le.solution

end

end RH.Hardy
