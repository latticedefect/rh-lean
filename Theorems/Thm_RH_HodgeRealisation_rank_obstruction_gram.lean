-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/HodgeRealisation.lean@640650dc (whole file except the chunks of the pasted duplicates (config spans); commit 640650dc, the Hodge realisation, its rank obstruction and converse) :: RH.Plans.HodgeRealisation.rank_obstruction_gram
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/HodgeRealisation.lean; laid out at the pin as module Plans.Nov02.HodgeRealisation = config preamble + lines 1-64, 68-549 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HodgeRealisation_rank_obstruction_gram
import Definitions.Def_RH_HodgeRealisation
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace RH.HodgeRealisation

section
open RH.Thesis
open Matrix

/-- **Rank obstruction, matrix form.** If the polarised Weil Gram matrix `weilGram x g` of `m` photon-orthogonal windows of
level `x` is positive definite (`Matrix.PosDef`) and `N x` is finite-dimensional, then `m + 1 <= dim N x`. -/
@[blueprint "thm:rh-hodgerealisation-rank-obstruction-gram"]
theorem rank_obstruction_gram (R : HodgeRealisation) {x : ℝ} (hx : 1 < x) [FiniteDimensional ℝ (R.N x)]
    {m : ℕ} (g : Fin m → ℝ → ℝ) (hg : ∀ i, IsWindow x (g i)) (hM : ∀ i, poleMoment (g i) = 0)
    (hG : (weilGram x g).PosDef) :
    m + 1 ≤ Module.finrank ℝ (R.N x) := by p2m_exact_reverting @P2MW.S_RH_HodgeRealisation_rank_obstruction_gram.solution

end

end RH.HodgeRealisation
