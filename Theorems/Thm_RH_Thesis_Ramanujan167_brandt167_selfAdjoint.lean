-- GENERATED statement from intake/raw/plans_2026-11-01/ramanujan167/Ramanujan167.lean@c713dab (whole file; namespace RH.Thesis.Ramanujan167) :: RH.Thesis.Ramanujan167.brandt167_selfAdjoint
-- (intake copy intake/raw/plans_2026-11-01/ramanujan167/Ramanujan167.lean; laid out at the pin as module Plans.Nov01.Ramanujan167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ramanujan167_brandt167_selfAdjoint
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.Ramanujan167

section
open Matrix

@[blueprint "thm:thesis-ramanujan167-brandt167-selfadjoint"]
theorem brandt167_selfAdjoint : diagonal mass167 * brandt167 = (diagonal mass167 * brandt167)ᵀ := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ramanujan167_brandt167_selfAdjoint.solution

end

end RH.Thesis.Ramanujan167
