-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/BrandtCharpoly.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt characteristic polynomial factors) :: RH.Connect.BrandtCharpoly.charpoly_factor_annihilates
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtCharpoly.lean; laid out at the pin as module Plans.Nov01.BrandtCharpoly = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_BrandtCharpoly_charpoly_factor_annihilates
import Definitions.Def_RH_Tower_BrandtCharpoly
import Mathlib.Algebra.Group.Defs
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

/-- The 15 by 15 integer matrix brandt167 satisfies (B - 3)(B^2 + B - 1) Q_b(B) = 0, where Q_b is the degree-12 polynomial with coefficients qbCoeffs evaluated by evalMat. -/
@[blueprint "thm:rh-connect-brandtcharpoly-charpoly-factor-annihilates"]
theorem charpoly_factor_annihilates :
    (brandt167 - 3 • 1) * (brandt167 * brandt167 + brandt167 - 1) * evalMat qbCoeffs brandt167 = 0 := by p2m_exact_reverting @P2MW.S_RH_Connect_BrandtCharpoly_charpoly_factor_annihilates.solution

end

end RH.Connect.BrandtCharpoly
