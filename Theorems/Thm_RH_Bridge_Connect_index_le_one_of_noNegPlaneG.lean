-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/Connect.lean@fadf030c (whole file; commit fadf030c, kappa<=1 => real index<=1 => photon-free span positivity) :: RH.Bridge.Connect.index_le_one_of_noNegPlaneG
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/Connect.lean; laid out at the pin as module Plans.Nov01.BridgeConnect = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_Connect_index_le_one_of_noNegPlaneG
import Definitions.Def_RH_DoorsMisc_BridgeVisibleZeros
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Bridge.Connect

section
open Matrix RH.Bridge.BrandtTower

/-- If the complexified form (u, v) ↦ ūᵀ M v of a real matrix M has no negative-definite plane (NegPlaneG fails for all u, v : ι → ℂ), then for all real vectors u, w there are real a, b, not both zero, with 0 ≤ (a·u + b·w)ᵀ M (a·u + b·w). Proof path: riemannHypothesis_of_matrices (photon-free positivity of the Weil Gram matrices at every level n ≥ 2 implies RH) and widen_core — the passage from a complex Hermitian form with no negative plane to real index at most 1, hence photon-free span positivity of the Weil Gram matrix. -/
@[blueprint "thm:rh-bridge-connect-index-le-one-of-nonegplaneg"]
theorem index_le_one_of_noNegPlaneG {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (h : ∀ u v : ι → ℂ, ¬ NegPlaneG (fun u v => star u ⬝ᵥ (M.map (↑) *ᵥ v)) u v) :
    ∀ u w : ι → ℝ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      0 ≤ (a • u + b • w) ⬝ᵥ (M *ᵥ (a • u + b • w)) := by p2m_exact_reverting @P2MW.S_RH_Bridge_Connect_index_le_one_of_noNegPlaneG.solution

end

end RH.Bridge.Connect
