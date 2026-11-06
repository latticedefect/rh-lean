-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt-golden link) :: RH.Connect.BrandtGolden.no_golden_root_167
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean; laid out at the pin as module Plans.Nov01.BrandtGolden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_BrandtGolden_no_golden_root_167
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.BrandtGolden

section
open Matrix

/-- `¬ ∃ t : ZMod 167, t ^ 2 + t - 1 = 0`. -/
@[blueprint "thm:rh-connect-brandtgolden-no-golden-root-167"]
theorem no_golden_root_167 : ¬ ∃ t : ZMod 167, t ^ 2 + t - 1 = 0 := by p2m_exact_reverting @P2MW.S_RH_Connect_BrandtGolden_no_golden_root_167.solution

end

end RH.Connect.BrandtGolden
