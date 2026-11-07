-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.bilin_symm
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_bilin_symm
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Flips

section
open Matrix
variable {ι : Type*} [Fintype ι]

/-- If `Aᵀ = A` then `w ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ w)`. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — the principle that along a continuous path of symmetric matrices, definiteness on the orthogonal complement of c is lost only through degeneracy. -/
@[blueprint "thm:rh-flips-bilin-symm"]
theorem bilin_symm (A : Matrix ι ι ℝ) (hsym : Aᵀ = A) (u w : ι → ℝ) :
    w ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ w) := by p2m_exact_reverting @P2MW.S_RH_Flips_bilin_symm.solution

end

end RH.Flips
