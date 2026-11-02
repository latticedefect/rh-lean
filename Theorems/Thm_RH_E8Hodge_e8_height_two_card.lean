-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean@c26d2a88 (whole file except the chunks of the pasted duplicates (config spans); commit c26d2a88, the rank-10 lattice U + E8(-1): Hodge index, Shioda, the 240 roots) :: RH.Plans.E8Hodge.e8_height_two_card
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean; laid out at the pin as module Plans.Nov02.E8Hodge = config preamble + lines 1-159, 163-759 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_E8Hodge_e8_height_two_card
import Definitions.Def_RH_E8Hodge
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.E8Hodge

section
open Matrix CartanMatrix

/-- **240 minimal sections.** In the Hodge model `U ⊕ E₈(−1)`, the integer classes of `T⊥ = E₈(−1)` with Shioda
height `−B(P, P) = 2` number exactly `240`. -/
@[blueprint "thm:rh-e8hodge-e8-height-two-card"]
theorem e8_height_two_card :
    {v : Fin 8 → ℤ | -latB (ι8 fun i => (v i : ℝ)) (ι8 fun i => (v i : ℝ)) = 2}.ncard = 240 := by p2m_exact_reverting @P2MW.S_RH_E8Hodge_e8_height_two_card.solution

end

end RH.E8Hodge
