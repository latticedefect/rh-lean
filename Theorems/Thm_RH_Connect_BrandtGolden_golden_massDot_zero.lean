-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt-golden link) :: RH.Connect.BrandtGolden.golden_massDot_zero
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean; laid out at the pin as module Plans.Nov01.BrandtGolden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_BrandtGolden_golden_massDot_zero
import Definitions.Def_RH_Lattice_BrandtGolden
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.BrandtGolden

section
open Matrix

/-- For rationals `a b`, `massDot (a • gold1 + b • gold2) = 0`. -/
@[blueprint "thm:rh-connect-brandtgolden-golden-massdot-zero"]
theorem golden_massDot_zero (a b : ℚ) :
    massDot (fun i => a * (gold1 i : ℚ) + b * (gold2 i : ℚ)) = 0 := by p2m_exact_reverting @P2MW.S_RH_Connect_BrandtGolden_golden_massDot_zero.solution

end

end RH.Connect.BrandtGolden
