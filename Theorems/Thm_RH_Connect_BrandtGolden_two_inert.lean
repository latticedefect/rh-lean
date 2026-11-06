-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt-golden link) :: RH.Connect.BrandtGolden.two_inert
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean; laid out at the pin as module Plans.Nov01.BrandtGolden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_BrandtGolden_two_inert
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.BrandtGolden

section
open Matrix

/-- `¬ ∃ t : ZMod 2, t ^ 2 + t - 1 = 0`. -/
@[blueprint "thm:rh-connect-brandtgolden-two-inert"]
theorem two_inert : ¬ ∃ t : ZMod 2, t ^ 2 + t - 1 = 0 := by p2m_exact_reverting @P2MW.S_RH_Connect_BrandtGolden_two_inert.solution

end

end RH.Connect.BrandtGolden
