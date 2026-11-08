-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/BrandtData.lean@3fa75e06 (whole file; commit 3fa75e06, the level-167 Brandt data) :: ClassicalRH.BrandtData.orbitA_kernel_ne_zero
-- (intake copy intake/raw/plans_2026-11-01/ruelle/BrandtData.lean; laid out at the pin as module Plans.Nov01.Ruelle.BrandtData = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_BrandtData_orbitA_kernel_ne_zero
import Definitions.Def_RH_Ruelle_BrandtData
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Ruelle.BrandtData

section
open Matrix

/-- The orbit-a kernel vector is nonzero (it has nonzero entries at positions
    4, 6, 7, 8). -/
@[blueprint "thm:rh-ruelle-brandtdata-orbita-kernel-ne-zero"]
theorem orbitA_kernel_ne_zero : orbitA_kernel ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_BrandtData_orbitA_kernel_ne_zero.solution

end

end RH.Ruelle.BrandtData
