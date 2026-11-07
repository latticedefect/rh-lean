-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/VisibleZeros.lean@fadf030c (whole file; commit fadf030c, a level with no negative plane has no visible off-line zero) :: RH.Bridge.VisibleZeros.visible_on_line_of_noNegPlane
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/VisibleZeros.lean; laid out at the pin as module Plans.Nov01.BridgeVisibleZeros = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_VisibleZeros_visible_on_line_of_noNegPlane
import Definitions.Def_RH_DoorsMisc_BridgeVisibleZeros
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Bridge.VisibleZeros

section
open Complex RH.Bridge.BrandtTower

/-- Let Z be a LevelZeroSum for Ξ and height H on a ℂ-module V (listed zeros of Ξ with |Im s| < H, linearly independent functionals ev s and pole, tail bounded by ε < 1 times the energy, window form Q equal to the explicit sum), with Ξ s = 0 implying Ξ(1 − conj s) = 0. If Z.Q has no negative-definite plane, then every zero s of Ξ with |Im s| < H has Re s = 1/2. Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — a level with no negative plane has no visible off-line zero pair, so its visible zeros lie on the critical line. -/
@[blueprint "thm:rh-bridge-visiblezeros-visible-on-line-of-nonegplane"]
theorem visible_on_line_of_noNegPlane {Ξ : ℂ → ℂ} {H : ℝ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hpartner : ∀ s, Ξ s = 0 → Ξ (1 - (starRingEnd ℂ) s) = 0) (Z : LevelZeroSum Ξ H V)
    (hκ : ∀ u v, ¬ NegPlaneG Z.Q u v) :
    ∀ s, |s.im| < H → Ξ s = 0 → s.re = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Bridge_VisibleZeros_visible_on_line_of_noNegPlane.solution

end

end RH.Bridge.VisibleZeros
