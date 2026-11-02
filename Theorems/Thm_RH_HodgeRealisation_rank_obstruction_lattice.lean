-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/HodgeRealisation.lean@640650dc (whole file except the chunks of the pasted duplicates (config spans); commit 640650dc, the Hodge realisation, its rank obstruction and converse) :: RH.Plans.HodgeRealisation.rank_obstruction_lattice
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/HodgeRealisation.lean; laid out at the pin as module Plans.Nov02.HodgeRealisation = config preamble + lines 1-64, 68-549 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HodgeRealisation_rank_obstruction_lattice
import Definitions.Def_RH_HodgeRealisation
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace RH.HodgeRealisation

section
open RH.Thesis
open Matrix

/-- **Rank obstruction for the rank-10 lattice `U (+) E8(-1)`.** If `N x` is linearly isomorphic to `(Fin 2 (+) Fin 8) -> R`
(the underlying space of the lattice in `E8Hodge.lean`; `lattice_hodgeHyp` there shows that lattice itself satisfies the
Hodge hypothesis with `H = e + f`), then no more than `9` photon-orthogonal windows of one level can have a positive-definite
polarised Weil Gram matrix. Only the dimension 10 is used, not the E8 Gram form. -/
@[blueprint "thm:rh-hodgerealisation-rank-obstruction-lattice"]
theorem rank_obstruction_lattice (R : HodgeRealisation) {x : ℝ} (hx : 1 < x)
    (e : R.N x ≃ₗ[ℝ] ((Fin 2 ⊕ Fin 8) → ℝ))
    {m : ℕ} (g : Fin m → ℝ → ℝ) (hg : ∀ i, IsWindow x (g i)) (hM : ∀ i, poleMoment (g i) = 0)
    (hG : (weilGram x g).PosDef) : m ≤ 9 := by p2m_exact_reverting @P2MW.S_RH_HodgeRealisation_rank_obstruction_lattice.solution

end

end RH.HodgeRealisation
