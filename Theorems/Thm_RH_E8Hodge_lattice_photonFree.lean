-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean@c26d2a88 (whole file except the chunks of the pasted duplicates (config spans); commit c26d2a88, the rank-10 lattice U + E8(-1): Hodge index, Shioda, the 240 roots) :: RH.Plans.E8Hodge.lattice_photonFree
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean; laid out at the pin as module Plans.Nov02.E8Hodge = config preamble + lines 1-159, 163-759 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_E8Hodge_lattice_photonFree
import Definitions.Def_RH_E8Hodge
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.E8Hodge

section
open Matrix CartanMatrix

/-- **The dictionary with the Weil side.** The matrix `A₀ = (−U) ⊕ E₈` has `x₀ = H` with `c = A₀ x₀`, pole moment
`R = ⟨c, x₀⟩ = −2 < 0`, and it is **photon-free positive**: `⟨c, w⟩ = 0 ⟹ wᵀ A₀ w ≥ 0`. This is the exact shape of the
Weil-form hypothesis `PFMat` (positivity of the Gram matrix on pole-free classes), by `photonFree_iff_hodgeHyp`. -/
@[blueprint "thm:rh-e8hodge-lattice-photonfree"]
theorem lattice_photonFree :
    (A0 *ᵥ Hcls) ⬝ᵥ Hcls = -2 ∧
      ∀ w : Idx → ℝ, (A0 *ᵥ Hcls) ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A0 *ᵥ w) := by p2m_exact_reverting @P2MW.S_RH_E8Hodge_lattice_photonFree.solution

end

end RH.E8Hodge
