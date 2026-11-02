-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/HodgeRealisation.lean@640650dc (whole file except the chunks of the pasted duplicates (config spans); commit 640650dc, the Hodge realisation, its rank obstruction and converse) :: RH.Plans.HodgeRealisation.rank_obstruction
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/HodgeRealisation.lean; laid out at the pin as module Plans.Nov02.HodgeRealisation = config preamble + lines 1-64, 68-549 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HodgeRealisation_rank_obstruction
import Definitions.Def_RH_HodgeRealisation
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.HodgeRealisation

section
open RH.Thesis
open RH.ConnectWeil Matrix

/-- **The rank obstruction.** Let `R` be a Hodge realisation with `N x` finite-dimensional, `x > 1`, and `g_1, .., g_m`
photon-orthogonal windows of level `x` such that `weilForm x (sum v_i g_i) > 0` for every nonzero `v` (the polarised Weil Gram
matrix is positive definite of rank `m`). Then `m + 1 <= dim N x`, i.e. `m <= dim N x - 1`. Proof: `v |-> U (sum v_i g_i)` is injective
with `B`-negative-definite range orthogonal to `H`, and `B H H > 0` puts `H` outside the range. It bounds the number of independent
positive directions of the Weil form at one level; it does not refute infinite-dimensional `N x`. -/
@[blueprint "thm:rh-hodgerealisation-rank-obstruction"]
theorem rank_obstruction (R : HodgeRealisation) {x : ℝ} (hx : 1 < x) [FiniteDimensional ℝ (R.N x)]
    {m : ℕ} (g : Fin m → ℝ → ℝ) (hg : ∀ i, IsWindow x (g i)) (hM : ∀ i, poleMoment (g i) = 0)
    (hpd : ∀ v : Fin m → ℝ, v ≠ 0 → 0 < weilForm x (combo g v)) :
    m + 1 ≤ Module.finrank ℝ (R.N x) := by p2m_exact_reverting @P2MW.S_RH_HodgeRealisation_rank_obstruction.solution

end

end RH.HodgeRealisation
