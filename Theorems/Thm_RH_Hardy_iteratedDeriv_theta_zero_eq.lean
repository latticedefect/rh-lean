-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.iteratedDeriv_theta_zero_eq
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_iteratedDeriv_theta_zero_eq
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hardy

section
open Complex Filter Topology Real

/-- `θ(0, ·)` is `Θ₄` moved to the cusp at `−1`, derivative by derivative. -/
@[blueprint "thm:rh-hardy-iteratedderiv-theta-zero-eq"]
theorem iteratedDeriv_theta_zero_eq (j : ℕ) (τ : ℂ) :
    iteratedDeriv j (jacobiTheta₂ 0) τ = iteratedDeriv j (jacobiTheta₂ (1 / 2)) (τ + 1) := by p2m_exact_reverting @P2MW.S_RH_Hardy_iteratedDeriv_theta_zero_eq.solution

end

end RH.Hardy
