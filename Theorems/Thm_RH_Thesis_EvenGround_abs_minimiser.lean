-- GENERATED statement from intake/raw/plans_2026-11-01/evenground/EvenGround.lean@5ee6789 (whole file; namespace RH.Thesis.EvenGround) :: RH.Thesis.EvenGround.abs_minimiser
-- (intake copy intake/raw/plans_2026-11-01/evenground/EvenGround.lean; laid out at the pin as module Plans.Nov01.EvenGround = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit20 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_EvenGround_abs_minimiser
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

/-- `|v|` of a minimiser is a minimiser. -/
@[blueprint "thm:thesis-evenground-abs-minimiser"]
theorem abs_minimiser (A : Matrix n n ℝ) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (lam : ℝ)
    (hmin : ∀ w : n → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w)) {v : n → ℝ}
    (hv : v ⬝ᵥ (A *ᵥ v) = lam * (v ⬝ᵥ v)) :
    (fun i => |v i|) ⬝ᵥ (A *ᵥ fun i => |v i|) = lam * ((fun i => |v i|) ⬝ᵥ fun i => |v i|) := by p2m_exact_reverting @P2MW.S_RH_Thesis_EvenGround_abs_minimiser.solution

end

end RH.Thesis.EvenGround
