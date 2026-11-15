-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean@20af1c27 (whole file; commit 20af1c27, plans 2026-11-07/natural hodge: TowerLimit) :: RH.TowerLimit.card_negEigen_le_one_of_hodgeHyp
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean; laid out at the pin as module Plans.Nov07.TowerLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TowerLimit_card_negEigen_le_one_of_hodgeHyp
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Logic.Equiv.Defs

namespace RH.TowerLimit

section
open Matrix
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **At most one negative square.** If `Φ` is symmetric and has the Hodge hypothesis for `P`, then for every finite family
`v` the Gram matrix `[-Φ(vᵢ, vⱼ)]` is Hermitian with at most one negative eigenvalue. -/
@[blueprint "thm:rh-towerlimit-card-negeigen-le-one-of-hodgehyp"]
theorem card_negEigen_le_one_of_hodgeHyp (Φ : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, Φ x y = Φ y x) (P : V)
    (hH : RH.WeilCS.HodgeHyp Φ P) {m : ℕ} (v : Fin m → V) :
    ∃ hM : (Matrix.of fun i j => -Φ (v i) (v j)).IsHermitian,
      (Finset.univ.filter fun i => hM.eigenvalues i < 0).card ≤ 1 := by p2m_exact_reverting @P2MW.S_RH_TowerLimit_card_negEigen_le_one_of_hodgeHyp.solution

end

end RH.TowerLimit
