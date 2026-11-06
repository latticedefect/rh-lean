-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/BrandtData.lean@3fa75e06 (whole file; commit 3fa75e06, the level-167 Brandt data) :: ClassicalRH.BrandtData.B167_eichler_relation
-- (intake copy intake/raw/plans_2026-11-01/ruelle/BrandtData.lean; laid out at the pin as module Plans.Nov01.Ruelle.BrandtData = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_BrandtData_B167_eichler_relation
import Definitions.Def_RH_Ruelle_BrandtData
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Ruelle.BrandtData

section
open Matrix

/-- **Eichler relation**: `B167 · D167 = D167 · B167ᵀ`. This is the algebraic
    reason `3·D167 − B167·D167` (rather than `3·I − B167`) is the correct
    symmetric object carrying the Ramanujan bound — see `DelignePSD167.lean`. -/
@[blueprint "thm:rh-ruelle-brandtdata-b167-eichler-relation"]
theorem B167_eichler_relation : B167 * D167 = D167 * B167ᵀ := by p2m_exact_reverting @P2MW.S_RH_Ruelle_BrandtData_B167_eichler_relation.solution

end

end RH.Ruelle.BrandtData
