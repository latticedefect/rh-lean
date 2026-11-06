-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Brandt167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang on the Brandt 167 graph) :: ClassicalRH.LeeYang.Brandt167.J167_le_one
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Brandt167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Brandt167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Brandt167_J167_le_one
import Definitions.Def_RH_Ruelle_Brandt167
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Brandt167

noncomputable section
open Complex

/-- Every entry of `J167` is at most 1. -/
@[blueprint "thm:rh-ruelle-brandt167-j167-le-one"]
theorem J167_le_one : ∀ i j : Fin 15, J167 i j ≤ 1 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Brandt167_J167_le_one.solution

end

end RH.Ruelle.Brandt167
