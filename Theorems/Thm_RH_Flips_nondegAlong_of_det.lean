-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.nondegAlong_of_det
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_nondegAlong_of_det
import Definitions.Def_RH_DoorsMisc_Flips
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Set.Defs

namespace RH.Flips

section
open Matrix
open RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- If for each `t ∈ [2,b]` the path Gram matrix has nonzero determinant and some `x₀` solves `pathGram ψ t *ᵥ x₀ = pathPole ψ t` with `pathPole ψ t ⬝ᵥ x₀ ≠ 0`, then `NondegAlong ψ b`. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — nondegeneracy along the dilation path from level 2 to n+1 gives photon-free matrix positivity, span positivity and the widening step. -/
@[blueprint "thm:rh-flips-nondegalong-of-det"]
theorem nondegAlong_of_det {ψ : ι → ℝ → ℝ} [DecidableEq ι] {b : ℝ}
    (hdet : ∀ t ∈ Set.Icc 2 b, (pathGram ψ t).det ≠ 0)
    (hR : ∀ t ∈ Set.Icc 2 b, ∃ x₀ : ι → ℝ, pathGram ψ t *ᵥ x₀ = pathPole ψ t ∧ pathPole ψ t ⬝ᵥ x₀ ≠ 0) :
    NondegAlong ψ b := by p2m_exact_reverting @P2MW.S_RH_Flips_nondegAlong_of_det.solution

end

end RH.Flips
