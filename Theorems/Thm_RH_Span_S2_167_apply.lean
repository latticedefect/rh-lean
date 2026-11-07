-- GENERATED statement from intake/raw/plans_2026-11-01/span/Span.lean@84795f27 (whole file; commit 84795f27, scaffold_Tm167 and free_representation_iff) :: RH.Span.S2_167_apply
-- (intake copy intake/raw/plans_2026-11-01/span/Span.lean; laid out at the pin as module Plans.Nov01.Span = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Span_S2_167_apply
import Definitions.Def_RH_DoorsMisc_Span
import Definitions.Def_RH_Thesis_DelignePSD167
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Span

section
open Matrix Filter Topology
open RH.Thesis

/-- `S2_167 i j = (sqrtW167 i)⁻¹ * B167R i j * sqrtW167 j`. -/
@[blueprint "thm:rh-span-s2-167-apply"]
theorem S2_167_apply (i j : Fin 15) :
    S2_167 i j = (sqrtW167 i)⁻¹ * DelignePSD167.B167R i j * sqrtW167 j := by p2m_exact_reverting @P2MW.S_RH_Span_S2_167_apply.solution

end

end RH.Span
