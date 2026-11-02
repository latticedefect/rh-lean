-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean@8931fbe1 (whole file except the chunks of the pasted duplicates (config spans); commit 8931fbe1, the natural Hodge realisation and the level-167 finite model) :: RH.Plans.NaturalHodge.oddDiag_iff
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean; laid out at the pin as module Plans.Nov02.NaturalHodge = config preamble + lines 1-257, 261-907 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodge_oddDiag_iff
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_Weil
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.NaturalHodge

section
open MeasureTheory
open RH.WeilParity

/-- **The diagonal (non-linear) odd realisation is vacuous**: it exists iff `OddSectorPositive`. (This is the real-valued
shadow of the sealed `oddSectorPositive_iff_exists_eichlerGram`.) So only the linear version carries content, and its extra
input is `OddPolarisation`. -/
@[blueprint "thm:rh-naturalhodge-odddiag-iff"]
theorem oddDiag_iff : OddSectorPositive ↔ ∃ (B : LinearMap.BilinForm ℝ ℝ) (U : (ℝ → ℝ) → ℝ), (∀ v, B v v ≤ 0) ∧
    ∀ g, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = -(B (U g) (U g)) := by p2m_exact_reverting @P2MW.S_RH_NaturalHodge_oddDiag_iff.solution

end

end RH.NaturalHodge
