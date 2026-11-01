-- GENERATED statement from intake/raw/plans_2026-11-01/ramanujan167/Ramanujan167.lean@c713dab (whole file; namespace RH.Thesis.Ramanujan167) :: RH.Thesis.Ramanujan167.frob167_comm
-- (intake copy intake/raw/plans_2026-11-01/ramanujan167/Ramanujan167.lean; laid out at the pin as module Plans.Nov01.Ramanujan167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ramanujan167_frob167_comm
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.Thesis.Ramanujan167

section
open Matrix

/-- It is a symmetry of the 2-isogeny graph mod 167. -/
@[blueprint "thm:thesis-ramanujan167-frob167-comm"]
theorem frob167_comm : brandt167.submatrix frob167 frob167 = brandt167 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ramanujan167_frob167_comm.solution

end

end RH.Thesis.Ramanujan167
