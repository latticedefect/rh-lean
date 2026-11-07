-- GENERATED statement from intake/raw/plans_2026-11-01/span/Span.lean@84795f27 (whole file; commit 84795f27, scaffold_Tm167 and free_representation_iff) :: RH.Span.B167R_eichler_entry
-- (intake copy intake/raw/plans_2026-11-01/span/Span.lean; laid out at the pin as module Plans.Nov01.Span = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Span_B167R_eichler_entry
import Definitions.Def_RH_Thesis_BrandtData_Eichler
import Definitions.Def_RH_Thesis_DelignePSD167
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Span

section
open Matrix Filter Topology
open RH.Thesis

/-- Entrywise, B_ij · w_j = w_i · B_ji for the real Brandt matrix B167R and the Eichler weights w. -/
@[blueprint "thm:rh-span-b167r-eichler-entry"]
theorem B167R_eichler_entry (i j : Fin 15) :
    DelignePSD167.B167R i j * (BrandtData.eichlerWeights j : ℝ) =
      (BrandtData.eichlerWeights i : ℝ) * DelignePSD167.B167R j i := by p2m_exact_reverting @P2MW.S_RH_Span_B167R_eichler_entry.solution

end

end RH.Span
