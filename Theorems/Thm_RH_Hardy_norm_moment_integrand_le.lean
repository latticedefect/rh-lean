-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.norm_moment_integrand_le
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_norm_moment_integrand_le
import Definitions.Def_RH_Hardy
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hardy

section
open Complex Filter Topology Real
open scoped FourierTransform

@[blueprint "thm:rh-hardy-norm-moment-integrand-le"]
theorem norm_moment_integrand_le {M y₂ y₃ : ℝ} (hM : 0 ≤ M)
    (hA : ∀ ξ : ℝ, ‖PhiHat ξ‖ ≤ M * Real.exp (-2 * π * y₂ * |ξ|)) (k : ℕ) {x : ℂ} (hx : |x.im| ≤ y₃) (ξ : ℝ) :
    ‖(2 * π * I * ξ) ^ k * cexp (2 * π * I * ξ * x) * PhiHat ξ‖ ≤
      (2 * π) ^ k * M * (|ξ| ^ k * Real.exp (-(2 * π * (y₂ - y₃)) * |ξ|)) := by p2m_exact_reverting @P2MW.S_RH_Hardy_norm_moment_integrand_le.solution

end

end RH.Hardy
