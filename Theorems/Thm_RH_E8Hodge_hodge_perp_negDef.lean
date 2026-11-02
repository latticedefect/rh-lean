-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean@c26d2a88 (whole file except the chunks of the pasted duplicates (config spans); commit c26d2a88, the rank-10 lattice U + E8(-1): Hodge index, Shioda, the 240 roots) :: RH.Plans.E8Hodge.hodge_perp_negDef
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean; laid out at the pin as module Plans.Nov02.E8Hodge = config preamble + lines 1-159, 163-759 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_E8Hodge_hodge_perp_negDef
import Definitions.Def_RH_E8Hodge
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.E8Hodge

section
open RH.WeilCS
open Matrix CartanMatrix
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Shioda shape, abstract.** Let `B` be symmetric with the Hodge hypothesis for `H`, let `T ∋ H` be a subspace
(the trivial lattice, with `H` the ample class), and suppose `B` is nondegenerate on `T⊥`. Then `−B` is
**positive definite** on `T⊥`: this is the positivity of the Mordell–Weil height pairing `⟨P, Q⟩ = −B(P', Q')`
(where `P'` is the component of the section class in `T⊥`). -/
@[blueprint "thm:rh-e8hodge-hodge-perp-negdef"]
theorem hodge_perp_negDef {B : LinearMap.BilinForm ℝ V} {H : V} (hsym : ∀ x y, B x y = B y x)
    (h : HodgeHyp B H) (T : Submodule ℝ V) (hHT : H ∈ T)
    (hnd : ∀ D ∈ perp B T, (∀ E ∈ perp B T, B D E = 0) → D = 0) :
    ∀ D ∈ perp B T, D ≠ 0 → 0 < -B D D := by p2m_exact_reverting @P2MW.S_RH_E8Hodge_hodge_perp_negDef.solution

end

end RH.E8Hodge
