-- GENERATED statement from intake/raw/plans_2026-11-01/span/Span.lean@84795f27 (whole file; commit 84795f27, scaffold_Tm167 and free_representation_iff) :: RH.Span.sqrtW167_pos
-- (intake copy intake/raw/plans_2026-11-01/span/Span.lean; laid out at the pin as module Plans.Nov01.Span = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Span_sqrtW167_pos
import Definitions.Def_RH_DoorsMisc_Span
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Span

section
open Matrix Filter Topology
open RH.Thesis

/-- `0 < sqrtW167 i` for every `i : Fin 15`. -/
@[blueprint "thm:rh-span-sqrtw167-pos"]
theorem sqrtW167_pos (i : Fin 15) : 0 < sqrtW167 i := by p2m_exact_reverting @P2MW.S_RH_Span_sqrtW167_pos.solution

end

end RH.Span
