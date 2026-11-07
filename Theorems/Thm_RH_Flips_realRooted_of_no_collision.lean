-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.realRooted_of_no_collision
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_realRooted_of_no_collision
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Flips

section
open Matrix
variable {ι : Type*} [Fintype ι]

/-- For continuous monic quadratics X² + p t X + q t with nonzero discriminant on [a,b] and nonnegative discriminant at a, a real root exists for every t in [a,b]. -/
@[blueprint "thm:rh-flips-realrooted-of-no-collision"]
theorem realRooted_of_no_collision {a b : ℝ} (hab : a ≤ b) {p q : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc a b)) (hq : ContinuousOn q (Set.Icc a b))
    (hcoll : ∀ t ∈ Set.Icc a b, p t ^ 2 - 4 * q t ≠ 0) (ha : 0 ≤ p a ^ 2 - 4 * q a) :
    ∀ t ∈ Set.Icc a b, ∃ r : ℝ, r ^ 2 + p t * r + q t = 0 := by p2m_exact_reverting @P2MW.S_RH_Flips_realRooted_of_no_collision.solution

end

end RH.Flips
