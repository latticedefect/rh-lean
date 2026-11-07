-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.nondegOn_of_det_ne_zero
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_nondegOn_of_det_ne_zero
import Definitions.Def_RH_DoorsMisc_Flips
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace RH.Flips

section
open Matrix
variable {ι : Type*} [Fintype ι]

/-- If det A ≠ 0, A x₀ = c, and c·x₀ ≠ 0, then A is non-degenerate on c^⊥. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — the principle that along a continuous path of symmetric matrices, definiteness on the orthogonal complement of c is lost only through degeneracy. -/
@[blueprint "thm:rh-flips-nondegon-of-det-ne-zero"]
theorem nondegOn_of_det_ne_zero [DecidableEq ι] (A : Matrix ι ι ℝ) (c x₀ : ι → ℝ) (hdet : A.det ≠ 0)
    (hx : A *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ ≠ 0) : NondegOn A c := by p2m_exact_reverting @P2MW.S_RH_Flips_nondegOn_of_det_ne_zero.solution

end

end RH.Flips
