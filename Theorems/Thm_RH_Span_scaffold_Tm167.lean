-- GENERATED statement from intake/raw/plans_2026-11-01/span/Span.lean@84795f27 (whole file; commit 84795f27, scaffold_Tm167 and free_representation_iff) :: RH.Span.scaffold_Tm167
-- (intake copy intake/raw/plans_2026-11-01/span/Span.lean; laid out at the pin as module Plans.Nov01.Span = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Span_scaffold_Tm167
import Definitions.Def_RH_DoorsMisc_Span
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Span

section
open Matrix Filter Topology
open RH.Thesis

/-- There is a family `Tm` of Hermitian `15 × 15` real matrices with `Tm 2 = S2_167`. -/
@[blueprint "thm:rh-span-scaffold-tm167"]
theorem scaffold_Tm167 :
    ∃ Tm : ℕ → Matrix (Fin 15) (Fin 15) ℝ, (∀ m, (Tm m).IsHermitian) ∧ Tm 2 = S2_167 := by p2m_exact_reverting @P2MW.S_RH_Span_scaffold_Tm167.solution

end

end RH.Span
