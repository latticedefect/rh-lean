-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/VisibleZeros.lean@fadf030c (whole file; commit fadf030c, a level with no negative plane has no visible off-line zero) :: RH.Bridge.VisibleZeros.sylv_eval
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/VisibleZeros.lean; laid out at the pin as module Plans.Nov01.BridgeVisibleZeros = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_VisibleZeros_sylv_eval
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic

namespace RH.Bridge.VisibleZeros

section
open Complex
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [DecidableEq ι]
  (f : ι → V →ₗ[ℂ] ℂ) (e : ι → V) (he : ∀ i j, f i (e j) = if i = j then 1 else 0)
  {i₀ ia ib : ι} (h0a : i₀ ≠ ia) (h0b : i₀ ≠ ib) (hab : ia ≠ ib)

include he in
/-- If f_i(e_j) = δ_ij, then f_j(x·e_{i0} + y·(e_a − e_b)) = [j = i0]·x + y·([j = a] − [j = b]). Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — the Sylvester-plane linear algebra and zero-sum bookkeeping for visible zeros of a level. -/
@[blueprint "thm:rh-bridge-visiblezeros-sylv-eval"]
lemma sylv_eval (x y : ℂ) (j : ι) :
    f j (x • e i₀ + y • (e ia - e ib)) =
      (if j = i₀ then x else 0) + y * ((if j = ia then 1 else 0) - (if j = ib then 1 else 0)) := by p2m_exact_reverting @P2MW.S_RH_Bridge_VisibleZeros_sylv_eval.solution

end

end RH.Bridge.VisibleZeros
