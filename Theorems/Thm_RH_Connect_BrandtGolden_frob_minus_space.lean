-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt-golden link) :: RH.Connect.BrandtGolden.frob_minus_space
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean; laid out at the pin as module Plans.Nov01.BrandtGolden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_BrandtGolden_frob_minus_space
import Definitions.Def_RH_Lattice_BrandtGolden
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.Connect.BrandtGolden

section
open Matrix

/-- A rational vector is negated by the Frobenius swap exactly when it lies in the span of gold1 and gold2. -/
@[blueprint "thm:rh-connect-brandtgolden-frob-minus-space"]
theorem frob_minus_space (v : Fin 15 → ℚ) :
    (∀ i, v (frob167 i) = - v i) ↔ ∃ a b : ℚ, v = fun i => a * (gold1 i : ℚ) + b * (gold2 i : ℚ) := by p2m_exact_reverting @P2MW.S_RH_Connect_BrandtGolden_frob_minus_space.solution

end

end RH.Connect.BrandtGolden
