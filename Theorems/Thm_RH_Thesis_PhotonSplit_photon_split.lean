-- GENERATED statement from intake/raw/plans_2026-11-01/evenground/PhotonSplit.lean@5ee6789 (whole file; namespace RH.Thesis.PhotonSplit) :: RH.Thesis.PhotonSplit.photon_split
-- (intake copy intake/raw/plans_2026-11-01/evenground/PhotonSplit.lean; laid out at the pin as module Plans.Nov01.PhotonSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit20 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PhotonSplit_photon_split
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.PhotonSplit

section
open Matrix BigOperators
variable {n : Type*} [Fintype n]

@[blueprint "thm:thesis-photonsplit-photon-split"]
theorem photon_split (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (c x₀ : n → ℝ) (hx : A₀ *ᵥ x₀ = c) (t α : ℝ)
    (w : n → ℝ) (hw : c ⬝ᵥ w = 0) :
    (α • x₀ + w) ⬝ᵥ (A₀ *ᵥ (α • x₀ + w)) + t * (c ⬝ᵥ (α • x₀ + w)) ^ 2
      = α ^ 2 * (c ⬝ᵥ x₀) * (1 + t * (c ⬝ᵥ x₀)) + w ⬝ᵥ (A₀ *ᵥ w) := by p2m_exact_reverting @P2MW.S_RH_Thesis_PhotonSplit_photon_split.solution

end

end RH.Thesis.PhotonSplit
