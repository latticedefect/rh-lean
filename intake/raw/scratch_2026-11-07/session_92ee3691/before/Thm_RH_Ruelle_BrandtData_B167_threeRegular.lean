-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/BrandtData.lean@3fa75e06 (whole file; commit 3fa75e06, the level-167 Brandt data) :: ClassicalRH.BrandtData.B167_threeRegular
-- (intake copy intake/raw/plans_2026-11-01/ruelle/BrandtData.lean; laid out at the pin as module Plans.Nov01.Ruelle.BrandtData = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_BrandtData_B167_threeRegular
import Definitions.Def_RH_Ruelle_BrandtData
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Ruelle.BrandtData

section
open Matrix

/-- Every row of B₂(167) sums to 3.

    This reflects the fact that the Eisenstein series at level 167 is an
    eigenvector of T₂ with eigenvalue 2 + 1 = 3: summing row i gives the
    total degree-2 ideal count from class i, which equals q + 1 = 3. -/
@[blueprint "thm:rh-ruelle-brandtdata-b167-threeregular"]
theorem B167_threeRegular : ∀ i : Fin 15, ∑ j : Fin 15, B167 i j = 3 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_BrandtData_B167_threeRegular.solution

end

end RH.Ruelle.BrandtData
