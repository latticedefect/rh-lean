-- GENERATED statement from intake/raw/plans_2026-11-01/span/Span.lean@84795f27 (whole file; commit 84795f27, scaffold_Tm167 and free_representation_iff) :: RH.Span.sqrtW167_sq
-- (intake copy intake/raw/plans_2026-11-01/span/Span.lean; laid out at the pin as module Plans.Nov01.Span = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Span_sqrtW167_sq
import Definitions.Def_RH_DoorsMisc_Span
import Definitions.Def_RH_Thesis_BrandtData_Eichler
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Span

section
open Matrix Filter Topology
open RH.Thesis

/-- `sqrtW167 i * sqrtW167 i = (eichlerWeights i : ℝ)`. -/
@[blueprint "thm:rh-span-sqrtw167-sq"]
theorem sqrtW167_sq (i : Fin 15) :
    sqrtW167 i * sqrtW167 i = (BrandtData.eichlerWeights i : ℝ) := by p2m_exact_reverting @P2MW.S_RH_Span_sqrtW167_sq.solution

end

end RH.Span
