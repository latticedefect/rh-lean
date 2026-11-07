-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.photonFree_signature
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_photonFree_signature
import Definitions.Def_RH_Tower_Hodge
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Hodge

section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Hodge index signature: for symmetric A0 with A0 x0 = c, c.x0 < 0 and photon-free positivity, every subspace on which negForm A0 is positive definite has dimension at most 1, and a one-dimensional such subspace exists. -/
@[blueprint "thm:rh-hodge-photonfree-signature"]
theorem photonFree_signature (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (c x₀ : n → ℝ)
    (hx : A₀ *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ < 0)
    (hpf : ∀ w : n → ℝ, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A₀ *ᵥ w)) :
    (∀ W : Submodule ℝ (n → ℝ), (∀ w ∈ W, w ≠ 0 → 0 < negForm A₀ w w) → Module.finrank ℝ W ≤ 1) ∧
      (∃ W : Submodule ℝ (n → ℝ), (∀ w ∈ W, w ≠ 0 → 0 < negForm A₀ w w) ∧ Module.finrank ℝ W = 1) := by p2m_exact_reverting @P2MW.S_RH_Hodge_photonFree_signature.solution

end

end RH.Hodge
