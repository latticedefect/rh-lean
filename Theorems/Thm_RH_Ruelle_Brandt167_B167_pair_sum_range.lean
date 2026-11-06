-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Brandt167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang on the Brandt 167 graph) :: ClassicalRH.LeeYang.Brandt167.B167_pair_sum_range
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Brandt167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Brandt167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Brandt167_B167_pair_sum_range
import Definitions.Def_RH_Ruelle_BrandtData
import Mathlib.Data.Complex.Basic

namespace RH.Ruelle.Brandt167

noncomputable section
open Complex RH.Ruelle.BrandtData

/-- The integer bound underlying `J167`'s range: every entry pair sum lies in `[0, 6]`.
    Discharged by `decide` over the 225 concrete integer entries of `B167`. -/
@[blueprint "thm:rh-ruelle-brandt167-b167-pair-sum-range"]
theorem B167_pair_sum_range : ∀ i j : Fin 15, 0 ≤ B167 i j + B167 j i ∧ B167 i j + B167 j i ≤ 6 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Brandt167_B167_pair_sum_range.solution

end

end RH.Ruelle.Brandt167
