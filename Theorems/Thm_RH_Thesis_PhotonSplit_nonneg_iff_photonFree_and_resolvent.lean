-- GENERATED statement from intake/raw/plans_2026-11-01/evenground/PhotonSplit.lean@5ee6789 (whole file; namespace RH.Thesis.PhotonSplit) :: RH.Thesis.PhotonSplit.nonneg_iff_photonFree_and_resolvent
-- (intake copy intake/raw/plans_2026-11-01/evenground/PhotonSplit.lean; laid out at the pin as module Plans.Nov01.PhotonSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit20 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PhotonSplit_nonneg_iff_photonFree_and_resolvent
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.PhotonSplit

section
open Matrix BigOperators
variable {n : Type*} [Fintype n]

@[blueprint "thm:thesis-photonsplit-nonneg-iff-photonfree-and-resolvent"]
theorem nonneg_iff_photonFree_and_resolvent (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (c x₀ : n → ℝ)
    (hx : A₀ *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ ≠ 0) (t : ℝ) :
    (∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (A₀ *ᵥ v) + t * (c ⬝ᵥ v) ^ 2) ↔
      ((∀ w : n → ℝ, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A₀ *ᵥ w)) ∧ 0 ≤ (c ⬝ᵥ x₀) * (1 + t * (c ⬝ᵥ x₀))) := by p2m_exact_reverting @P2MW.S_RH_Thesis_PhotonSplit_nonneg_iff_photonFree_and_resolvent.solution

end

end RH.Thesis.PhotonSplit
