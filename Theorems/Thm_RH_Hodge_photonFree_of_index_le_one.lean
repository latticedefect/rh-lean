-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.photonFree_of_index_le_one
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_photonFree_of_index_le_one
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Hodge

section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- For symmetric A0 with A0 x0 = c and c.x0 < 0, if every pair u, w has a nonzero combination with non-negative A0-square, then A0 is non-negative on the hyperplane c-perp. Proof path: riemannHypothesis_of_matrices (photon-free positivity of the Weil Gram matrix on windows, for every n ≥ 2, implies RH) — index at most 1 gives photon-free positivity. -/
@[blueprint "thm:rh-hodge-photonfree-of-index-le-one"]
theorem photonFree_of_index_le_one (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (c x₀ : n → ℝ)
    (hx : A₀ *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ < 0)
    (hidx : ∀ u w : n → ℝ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      0 ≤ (a • u + b • w) ⬝ᵥ (A₀ *ᵥ (a • u + b • w))) :
    ∀ w : n → ℝ, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A₀ *ᵥ w) := by p2m_exact_reverting @P2MW.S_RH_Hodge_photonFree_of_index_le_one.solution

end

end RH.Hodge
