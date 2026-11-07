-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.index_le_one_of_photonFree
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_index_le_one_of_photonFree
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

/-- Hodge index bound (index at most 1): if A0 x0 = c and A0 is non-negative on the hyperplane c-perp (photon-free positivity), then for any u, w some nonzero combination a u + b w has non-negative A0-square; no symmetry or sign of R is needed. Proof path: riemannHypothesis_of_matrices (photon-free positivity of the Weil Gram matrix on windows, for every n ≥ 2, implies RH) — photon-free positivity gives index at most 1, with no symmetry or sign hypothesis. -/
@[blueprint "thm:rh-hodge-index-le-one-of-photonfree"]
theorem index_le_one_of_photonFree (A₀ : Matrix n n ℝ) (c x₀ : n → ℝ) (hx : A₀ *ᵥ x₀ = c)
    (hpf : ∀ w : n → ℝ, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A₀ *ᵥ w)) (u w : n → ℝ) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ (a • u + b • w) ⬝ᵥ (A₀ *ᵥ (a • u + b • w)) := by p2m_exact_reverting @P2MW.S_RH_Hodge_index_le_one_of_photonFree.solution

end

end RH.Hodge
