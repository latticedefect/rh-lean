-- GENERATED statement from intake/raw/plans_2026-11-01/hasse/WardIdentity.lean@8cebe31 (whole file; namespace ClassicalRH.Ward) :: ClassicalRH.Ward.brandt_row_sum
-- (intake copy intake/raw/plans_2026-11-01/hasse/WardIdentity.lean; laid out at the pin as module Plans.Nov01.WardIdentity = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ward_brandt_row_sum
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.Ward

section
open Finset Matrix

/-- The Brandt matrix at q = 2 has row sum q+1 = 3. -/
@[blueprint "thm:thesis-ward-brandt-row-sum"]
theorem brandt_row_sum
    {n : ℕ} [NeZero n]
    (B : Matrix (Fin n) (Fin n) ℝ)
    (h_row_sum : ∀ i, ∑ j, B i j = 3) :
    B.mulVec (fun _ => 1) = fun _ => (3 : ℝ) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ward_brandt_row_sum.solution

end

end RH.Thesis.Ward
