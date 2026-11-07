-- GENERATED statement from intake/raw/plans_2026-11-01/span/Span.lean@84795f27 (whole file; commit 84795f27, scaffold_Tm167 and free_representation_iff) :: RH.Span.three_sub_two_sqrt_two_gt
-- (intake copy intake/raw/plans_2026-11-01/span/Span.lean; laid out at the pin as module Plans.Nov01.Span = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Span_three_sub_two_sqrt_two_gt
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

/-- 1/6 < 3 - 2√2. -/
@[blueprint "thm:rh-span-three-sub-two-sqrt-two-gt"]
theorem three_sub_two_sqrt_two_gt : (1 / 6 : ℝ) < 3 - 2 * Real.sqrt 2 := by p2m_exact_reverting @P2MW.S_RH_Span_three_sub_two_sqrt_two_gt.solution

end

end RH.Span
