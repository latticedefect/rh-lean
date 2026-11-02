-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean@c26d2a88 (whole file except the chunks of the pasted duplicates (config spans); commit c26d2a88, the rank-10 lattice U + E8(-1): Hodge index, Shioda, the 240 roots) :: RH.Plans.E8Hodge.e8_roots_card
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean; laid out at the pin as module Plans.Nov02.E8Hodge = config preamble + lines 1-159, 163-759 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_E8Hodge_e8_roots_card
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.E8Hodge

section
open Matrix CartanMatrix

/-- **The E₈ root count.** The number of `v ∈ ℤ⁸` with `vᵀ E₈ v = 2` (the minimal vectors of the E₈ lattice, in
Cartan-matrix coordinates; the 240 sections of minimal height of a rational elliptic surface with no reducible
fibres) is finite and equals `240`. Certified by a pruned search whose output is length-checked and `Nodup`-checked
by the kernel (`decide +kernel`). -/
@[blueprint "thm:rh-e8hodge-e8-roots-card"]
theorem e8_roots_card :
    {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2}.Finite ∧ {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2}.ncard = 240 := by p2m_exact_reverting @P2MW.S_RH_E8Hodge_e8_roots_card.solution

end

end RH.E8Hodge
