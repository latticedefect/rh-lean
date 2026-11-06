-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/BrandtData.lean@3fa75e06 (whole file; commit 3fa75e06, the level-167 Brandt data) :: ClassicalRH.BrandtData.eichlerWeights_pos
-- (intake copy intake/raw/plans_2026-11-01/ruelle/BrandtData.lean; laid out at the pin as module Plans.Nov01.Ruelle.BrandtData = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_BrandtData_eichlerWeights_pos
import Definitions.Def_RH_Ruelle_BrandtData
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Ruelle.BrandtData

section
open Matrix

/-- Every weight is (strictly) positive, so `D167` is positive definite as a
    diagonal matrix. -/
@[blueprint "thm:rh-ruelle-brandtdata-eichlerweights-pos"]
theorem eichlerWeights_pos : ∀ i : Fin 15, 0 < eichlerWeights i := by p2m_exact_reverting @P2MW.S_RH_Ruelle_BrandtData_eichlerWeights_pos.solution

end

end RH.Ruelle.BrandtData
