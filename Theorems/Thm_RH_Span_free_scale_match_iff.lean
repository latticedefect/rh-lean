-- GENERATED statement from intake/raw/plans_2026-11-01/span/Span.lean@84795f27 (whole file; commit 84795f27, scaffold_Tm167 and free_representation_iff) :: RH.Span.free_scale_match_iff
-- (intake copy intake/raw/plans_2026-11-01/span/Span.lean; laid out at the pin as module Plans.Nov01.Span = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Span_free_scale_match_iff
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Span

section
open Matrix Filter Topology

/-- For quadratic forms `Q k` on real vector spaces that are nonnegative, homogeneous of degree 2 and not identically zero, and real numbers `r k → R`, there is a choice of vectors with `Q k (v k) - r k → 0` if and only if `0 ≤ R`. Proof path: zeta_ne_zero_of_krein_double and zeta_ne_zero_of_golden_fold (ζ s ≠ 0 for Re s > 1/2 whenever the Weil form on windows equals ‖A x g‖² − ‖K x (A x g)‖² with K a contraction) — the equivalence of such a representation with nonnegativity of the Weil form. -/
@[blueprint "thm:rh-span-free-scale-match-iff"]
theorem free_scale_match_iff {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (Q : ∀ k, V k → ℝ) (hQ : ∀ k v, 0 ≤ Q k v) (hhom : ∀ k (t : ℝ) v, Q k (t • v) = t ^ 2 * Q k v)
    (hnz : ∀ k, ∃ w, Q k w ≠ 0) (r : ℕ → ℝ) (R : ℝ) (hr : Tendsto r atTop (𝓝 R)) :
    (∃ v : ∀ k, V k, Tendsto (fun k => Q k (v k) - r k) atTop (𝓝 0)) ↔ 0 ≤ R := by p2m_exact_reverting @P2MW.S_RH_Span_free_scale_match_iff.solution

end

end RH.Span
