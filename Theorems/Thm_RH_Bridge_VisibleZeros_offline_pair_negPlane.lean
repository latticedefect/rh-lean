-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/VisibleZeros.lean@fadf030c (whole file; commit fadf030c, a level with no negative plane has no visible off-line zero) :: RH.Bridge.VisibleZeros.offline_pair_negPlane
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/VisibleZeros.lean; laid out at the pin as module Plans.Nov01.BridgeVisibleZeros = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_VisibleZeros_offline_pair_negPlane
import Definitions.Def_RH_DoorsMisc_BridgeVisibleZeros
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace RH.Bridge.VisibleZeros

section
open Complex RH.Bridge.BrandtTower

/-- Finite Sylvester lemma: if ℓ₀, a, b, pos_1..pos_r are linearly independent ℂ-linear functionals on a ℂ-module V and Q u v = Σ_i conj(pos_i u)·pos_i v − conj(ℓ₀ u)·ℓ₀ v + conj(a u)·b v + conj(b u)·a v, then there are u, v in V that are linearly independent with Re Q(p·u + q·v, p·u + q·v) < 0 for every (p, q) ≠ 0 (NegPlaneG Q u v). Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — a level with no negative plane has no visible off-line zero pair, so its visible zeros lie on the critical line. -/
@[blueprint "thm:rh-bridge-visiblezeros-offline-pair-negplane"]
theorem offline_pair_negPlane {V : Type*} [AddCommGroup V] [Module ℂ V] (ℓ₀ a b : V →ₗ[ℂ] ℂ) {r : ℕ}
    (pos : Fin r → V →ₗ[ℂ] ℂ)
    (hind : LinearIndependent ℂ
      (Fin.cons ℓ₀ (Fin.cons a (Fin.cons b pos)) : Fin (r + 3) → V →ₗ[ℂ] ℂ))
    (Q : V → V → ℂ)
    (hQ : ∀ u v, Q u v = ∑ i, (starRingEnd ℂ) (pos i u) * pos i v
      - (starRingEnd ℂ) (ℓ₀ u) * ℓ₀ v + ((starRingEnd ℂ) (a u) * b v + (starRingEnd ℂ) (b u) * a v)) :
    ∃ u v, NegPlaneG Q u v := by p2m_exact_reverting @P2MW.S_RH_Bridge_VisibleZeros_offline_pair_negPlane.solution

end

end RH.Bridge.VisibleZeros
