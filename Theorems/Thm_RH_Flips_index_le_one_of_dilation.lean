-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.index_le_one_of_dilation
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_index_le_one_of_dilation
import Definitions.Def_RH_DoorsMisc_Flips
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Flips

section
open Matrix
open RH.Thesis RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- Under `DilationContinuous` and `NondegAlong`, if `gram b (dilFam ψ b) *ᵥ x₀ = poleVec (dilFam ψ b)` and `poleVec ⬝ᵥ x₀ < 0`, then for all `u w` some nonzero combination `a•u + c•w` has nonnegative Gram square. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — nondegeneracy along the dilation path from level 2 to n+1 gives photon-free matrix positivity, span positivity and the widening step. -/
@[blueprint "thm:rh-flips-index-le-one-of-dilation"]
theorem index_le_one_of_dilation {ψ : ι → ℝ → ℝ} (hψ : ∀ i, IsWindow 2 (ψ i)) {b : ℝ} (hb : 2 ≤ b)
    (hcont : DilationContinuous ψ b) (hnd : NondegAlong ψ b) (x₀ : ι → ℝ)
    (hx : gram b (dilFam ψ b) *ᵥ x₀ = poleVec (dilFam ψ b)) (hR : poleVec (dilFam ψ b) ⬝ᵥ x₀ < 0) :
    ∀ u w : ι → ℝ, ∃ a c : ℝ, (a ≠ 0 ∨ c ≠ 0) ∧
      0 ≤ (a • u + c • w) ⬝ᵥ (gram b (dilFam ψ b) *ᵥ (a • u + c • w)) := by p2m_exact_reverting @P2MW.S_RH_Flips_index_le_one_of_dilation.solution

end

end RH.Flips
