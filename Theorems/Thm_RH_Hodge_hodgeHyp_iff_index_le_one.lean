-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.hodgeHyp_iff_index_le_one
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_hodgeHyp_iff_index_le_one
import Definitions.Def_RH_Tower_Hodge
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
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

/-- For symmetric A0 with A0 x0 = c and c.x0 < 0, the Hodge hypothesis for (negForm A0, x0) is equivalent to every pair u, w having a nonzero combination with non-negative A0-square. Proof path: riemannHypothesis_of_matrices (photon-free positivity of the Weil Gram matrix on windows, for every n ≥ 2, implies RH) — the Hodge hypothesis is equivalent to A0 having no 2-dimensional negative subspace. -/
@[blueprint "thm:rh-hodge-hodgehyp-iff-index-le-one"]
theorem hodgeHyp_iff_index_le_one (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (c x₀ : n → ℝ)
    (hx : A₀ *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ < 0) :
    HodgeHyp (negForm A₀) x₀ ↔ ∀ u w : n → ℝ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      0 ≤ (a • u + b • w) ⬝ᵥ (A₀ *ᵥ (a • u + b • w)) := by p2m_exact_reverting @P2MW.S_RH_Hodge_hodgeHyp_iff_index_le_one.solution

end

end RH.Hodge
