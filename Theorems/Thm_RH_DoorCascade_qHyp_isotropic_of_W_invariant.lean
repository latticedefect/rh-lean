-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.qHyp_isotropic_of_W_invariant
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_qHyp_isotropic_of_W_invariant
import Definitions.Def_RH_Tower_DoorCascade
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If a set S is closed under Wswap and qHyp is non-negative on S, then qHyp vanishes on S. -/
@[blueprint "thm:rh-doorcascade-qhyp-isotropic-of-w-invariant"]
theorem qHyp_isotropic_of_W_invariant (S : Set (E × E)) (hW : ∀ x ∈ S, Wswap x ∈ S)
    (hpos : ∀ x ∈ S, 0 ≤ qHyp x) : ∀ x ∈ S, qHyp x = 0 := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_qHyp_isotropic_of_W_invariant.solution

end

end RH.DoorCascade
