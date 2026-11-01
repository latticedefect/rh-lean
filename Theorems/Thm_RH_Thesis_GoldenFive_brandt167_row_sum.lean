-- GENERATED statement from intake/raw/plans_2026-11-01/golden5/GoldenFive.lean@12f9622 (whole file; namespace RH.Thesis.GoldenFive) :: RH.Thesis.GoldenFive.brandt167_row_sum
-- (intake copy intake/raw/plans_2026-11-01/golden5/GoldenFive.lean; laid out at the pin as module Plans.Nov01.GoldenFive = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GoldenFive_brandt167_row_sum
import Definitions.Def_RH_Thesis_GoldenFive
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.GoldenFive

section
open Matrix

@[blueprint "thm:thesis-goldenfive-brandt167-row-sum"]
theorem brandt167_row_sum : brandt167 *ᵥ (fun _ => 1) = fun _ => 3 := by p2m_exact_reverting @P2MW.S_RH_Thesis_GoldenFive_brandt167_row_sum.solution

end

end RH.Thesis.GoldenFive
