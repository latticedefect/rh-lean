-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.quad_expand
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_quad_expand
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Flips

section
open Matrix
variable {ι : Type*} [Fintype ι]

/-- `(w + s•u) ⬝ᵥ A(w + s•u) = w⬝Aw + s(w⬝Au) + s(u⬝Aw) + s²(u⬝Au)`. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — the principle that along a continuous path of symmetric matrices, definiteness on the orthogonal complement of c is lost only through degeneracy. -/
@[blueprint "thm:rh-flips-quad-expand"]
theorem quad_expand (A : Matrix ι ι ℝ) (w u : ι → ℝ) (s : ℝ) :
    (w + s • u) ⬝ᵥ (A *ᵥ (w + s • u)) =
      w ⬝ᵥ (A *ᵥ w) + s * (w ⬝ᵥ (A *ᵥ u)) + s * (u ⬝ᵥ (A *ᵥ w)) + s ^ 2 * (u ⬝ᵥ (A *ᵥ u)) := by p2m_exact_reverting @P2MW.S_RH_Flips_quad_expand.solution

end

end RH.Flips
