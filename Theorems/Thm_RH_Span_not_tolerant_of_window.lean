-- GENERATED statement from intake/raw/plans_2026-11-01/span/Span.lean@84795f27 (whole file; commit 84795f27, scaffold_Tm167 and free_representation_iff) :: RH.Span.not_tolerant_of_window
-- (intake copy intake/raw/plans_2026-11-01/span/Span.lean; laid out at the pin as module Plans.Nov01.Span = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Span_not_tolerant_of_window
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Span

section
open Matrix Filter Topology

/-- If `E < (3/4)(3 - 2√2) V`, then `(3 - 2√2) N ≤ L`, `(3/4) V ≤ N` and `L ≤ E` cannot all hold. -/
@[blueprint "thm:rh-span-not-tolerant-of-window"]
theorem not_tolerant_of_window {L N V E : ℝ}
    (hsmall : E < (3 / 4 : ℝ) * (3 - 2 * Real.sqrt 2) * V) :
    ¬ ((3 - 2 * Real.sqrt 2) * N ≤ L ∧ (3 / 4 : ℝ) * V ≤ N ∧ L ≤ E) := by p2m_exact_reverting @P2MW.S_RH_Span_not_tolerant_of_window.solution

end

end RH.Span
