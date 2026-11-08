-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/BrandtData.lean@3fa75e06 (whole file; commit 3fa75e06, the level-167 Brandt data) :: ClassicalRH.BrandtData.orbitA_divisibility
-- (intake copy intake/raw/plans_2026-11-01/ruelle/BrandtData.lean; laid out at the pin as module Plans.Nov01.Ruelle.BrandtData = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_BrandtData_orbitA_divisibility
import Definitions.Def_RH_Ruelle_BrandtData
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Ruelle.BrandtData

section
open Matrix

/-- `(B₂(167)² + B₂(167) − I) · w = 0`.

    This witnesses that the orbit-a polynomial T² + T − 1 divides the minimal
    polynomial (and hence the characteristic polynomial) of B₂(167) over ℤ.
    The roots 1/φ = (−1+√5)/2 and −φ = (−1−√5)/2 are genuine eigenvalues of
    the Brandt matrix, confirming the golden-ratio structure of the Hecke
    spectrum at level 167. -/
@[blueprint "thm:rh-ruelle-brandtdata-orbita-divisibility"]
theorem orbitA_divisibility :
    (B167 ^ 2 + B167 - 1) *ᵥ orbitA_kernel = 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_BrandtData_orbitA_divisibility.solution

end

end RH.Ruelle.BrandtData
