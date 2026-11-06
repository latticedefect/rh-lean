-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt-golden link) :: RH.Connect.BrandtGolden.frob167_comm
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean; laid out at the pin as module Plans.Nov01.BrandtGolden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_BrandtGolden_frob167_comm
import Definitions.Def_RH_Lattice_BrandtGolden
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.Connect.BrandtGolden

section
open Matrix

/-- `brandt167.submatrix frob167 frob167 = brandt167`. -/
@[blueprint "thm:rh-connect-brandtgolden-frob167-comm"]
theorem frob167_comm : brandt167.submatrix frob167 frob167 = brandt167 := by p2m_exact_reverting @P2MW.S_RH_Connect_BrandtGolden_frob167_comm.solution

end

end RH.Connect.BrandtGolden
