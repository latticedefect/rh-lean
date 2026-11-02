-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean@c26d2a88 (whole file except the chunks of the pasted duplicates (config spans); commit c26d2a88, the rank-10 lattice U + E8(-1): Hodge index, Shioda, the 240 roots) :: RH.Plans.E8Hodge.shioda_e8
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean; laid out at the pin as module Plans.Nov02.E8Hodge = config preamble + lines 1-159, 163-759 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_E8Hodge_shioda_e8
import Definitions.Def_RH_E8Hodge
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.E8Hodge

section
open Matrix CartanMatrix

/-- **Shioda for the rational elliptic surface, E₈ case.** In `NS = U ⊕ E₈(−1)` with trivial lattice `T = U ∋ H`:
(1) `T⊥` is the E₈ summand; (2) the height `−B(ι w, ι w)` on it **is** the E₈ Cartan form `wᵀ C w`;
(3) it is positive definite, obtained here from the *abstract* Hodge-index statement `hodge_perp_negDef`
(`HodgeHyp` for `(B, H)` plus nondegeneracy of `B` on `T⊥`, i.e. `det C = 1`). -/
@[blueprint "thm:rh-e8hodge-shioda-e8"]
theorem shioda_e8 :
    (∀ D ∈ perp latB Tu, ∃ w, D = ι8 w) ∧
    (∀ w : Fin 8 → ℝ, -latB (ι8 w) (ι8 w) = w ⬝ᵥ (C8 *ᵥ w)) ∧
    (∀ w : Fin 8 → ℝ, w ≠ 0 → 0 < -latB (ι8 w) (ι8 w)) := by p2m_exact_reverting @P2MW.S_RH_E8Hodge_shioda_e8.solution

end

end RH.E8Hodge
