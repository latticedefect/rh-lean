-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/BrandtCharpoly.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt characteristic polynomial factors) :: RH.Connect.BrandtCharpoly.golden_factor_not_global
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtCharpoly.lean; laid out at the pin as module Plans.Nov01.BrandtCharpoly = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_BrandtCharpoly_golden_factor_not_global
import Definitions.Def_RH_Tower_BrandtCharpoly
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.BrandtCharpoly

section
open Matrix

/-- The matrix brandt167^2 + brandt167 - 1 is not the zero matrix, so brandt167 is not annihilated by T^2 + T - 1 alone. -/
@[blueprint "thm:rh-connect-brandtcharpoly-golden-factor-not-global"]
theorem golden_factor_not_global : brandt167 * brandt167 + brandt167 - 1 ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Connect_BrandtCharpoly_golden_factor_not_global.solution

end

end RH.Connect.BrandtCharpoly
