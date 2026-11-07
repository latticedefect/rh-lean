-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/VisibleZeros.lean@fadf030c (whole file; commit fadf030c, a level with no negative plane has no visible off-line zero) :: RH.Bridge.VisibleZeros.exists_dual_vectors
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/VisibleZeros.lean; laid out at the pin as module Plans.Nov01.BridgeVisibleZeros = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_VisibleZeros_exists_dual_vectors
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace RH.Bridge.VisibleZeros

section
open Complex

/-- If f is a linearly independent finite family of ℂ-linear functionals on a ℂ-module V, there are vectors e_j in V with f_i(e_j) = 1 when i = j and 0 otherwise. Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — the Sylvester-plane linear algebra and zero-sum bookkeeping for visible zeros of a level. -/
@[blueprint "thm:rh-bridge-visiblezeros-exists-dual-vectors"]
theorem exists_dual_vectors {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : ι → V →ₗ[ℂ] ℂ) (hf : LinearIndependent ℂ f) :
    ∃ e : ι → V, ∀ i j, f i (e j) = if i = j then 1 else 0 := by p2m_exact_reverting @P2MW.S_RH_Bridge_VisibleZeros_exists_dual_vectors.solution

end

end RH.Bridge.VisibleZeros
