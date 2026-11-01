-- GENERATED statement from intake/raw/plans_2026-11-01/evenground/EvenGround.lean@5ee6789 (whole file; namespace RH.Thesis.EvenGround) :: RH.Thesis.EvenGround.quadForm_abs_le
-- (intake copy intake/raw/plans_2026-11-01/evenground/EvenGround.lean; laid out at the pin as module Plans.Nov01.EvenGround = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit20 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_EvenGround_quadForm_abs_le
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.EvenGround

section
open Matrix BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n]

@[blueprint "thm:thesis-evenground-quadform-abs-le"]
theorem quadForm_abs_le (A : Matrix n n ℝ) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (v : n → ℝ) :
    (fun i => |v i|) ⬝ᵥ (A *ᵥ fun i => |v i|) ≤ v ⬝ᵥ (A *ᵥ v) := by p2m_exact_reverting @P2MW.S_RH_Thesis_EvenGround_quadForm_abs_le.solution

end

end RH.Thesis.EvenGround
