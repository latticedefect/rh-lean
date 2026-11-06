-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt-golden link) :: RH.Connect.BrandtGolden.golden_in_AL_plus
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean; laid out at the pin as module Plans.Nov01.BrandtGolden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_BrandtGolden_golden_in_AL_plus
import Definitions.Def_RH_Lattice_BrandtGolden
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.BrandtGolden

section
open Matrix

/-- For a linear map `W` on `ℚ^15` satisfying `CuspidalFrobAL W` (that is, `W v = -swapVec v` whenever `massDot v = 0`), `W` fixes every vector `a • gold1 + b • gold2`. -/
@[blueprint "thm:rh-connect-brandtgolden-golden-in-al-plus"]
theorem golden_in_AL_plus (W : (Fin 15 → ℚ) →ₗ[ℚ] (Fin 15 → ℚ)) (hW : CuspidalFrobAL W) (a b : ℚ) :
    W (fun i => a * (gold1 i : ℚ) + b * (gold2 i : ℚ)) = fun i => a * (gold1 i : ℚ) + b * (gold2 i : ℚ) := by p2m_exact_reverting @P2MW.S_RH_Connect_BrandtGolden_golden_in_AL_plus.solution

end

end RH.Connect.BrandtGolden
