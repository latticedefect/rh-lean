-- GENERATED statement from intake/raw/plans_2026-11-01/span/Span.lean@84795f27 (whole file; commit 84795f27, scaffold_Tm167 and free_representation_iff) :: RH.Span.free_representation_iff
-- (intake copy intake/raw/plans_2026-11-01/span/Span.lean; laid out at the pin as module Plans.Nov01.Span = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Span_free_representation_iff
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Span

section
open Matrix Filter Topology

/-- For `0 ≤ c ≤ 1` and `W : X → ℝ`, there exist `A : X → ℝ` and `K : ℝ → ℝ` with `‖K v‖ ≤ c‖v‖` and `W x = ‖A x‖^2 - ‖K (A x)‖^2` for all `x` if and only if `W x ≥ 0` for all `x`. Proof path: zeta_ne_zero_of_krein_double and zeta_ne_zero_of_golden_fold (ζ s ≠ 0 for Re s > 1/2 whenever the Weil form on windows equals ‖A x g‖² − ‖K x (A x g)‖² with K a contraction) — the equivalence of such a representation with nonnegativity of the Weil form. -/
@[blueprint "thm:rh-span-free-representation-iff"]
theorem free_representation_iff {X : Type*} (W : X → ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∃ (A : X → ℝ) (K : ℝ → ℝ), (∀ v, ‖K v‖ ≤ c * ‖v‖) ∧ ∀ x, W x = ‖A x‖ ^ 2 - ‖K (A x)‖ ^ 2) ↔
      ∀ x, 0 ≤ W x := by p2m_exact_reverting @P2MW.S_RH_Span_free_representation_iff.solution

end

end RH.Span
