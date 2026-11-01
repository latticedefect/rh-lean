-- GENERATED statement from intake/raw/plans_2026-11-01/ramanujan167/Ramanujan167.lean@c713dab (whole file; namespace RH.Thesis.Ramanujan167) :: RH.Thesis.Ramanujan167.mass167_sum
-- (intake copy intake/raw/plans_2026-11-01/ramanujan167/Ramanujan167.lean; laid out at the pin as module Plans.Nov01.Ramanujan167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ramanujan167_mass167_sum
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.Ramanujan167

section
open Matrix

@[blueprint "thm:thesis-ramanujan167-mass167-sum"]
theorem mass167_sum : ∑ i, mass167 i = 83 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ramanujan167_mass167_sum.solution

end

end RH.Thesis.Ramanujan167
