-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean@20af1c27 (whole file; commit 20af1c27, plans 2026-11-07/natural hodge: TowerLimit) :: RH.TowerLimit.BrandtSystem.limit_card_negEigen_le_one
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean; laid out at the pin as module Plans.Nov07.TowerLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TowerLimit_BrandtSystem_limit_card_negEigen_le_one
import Definitions.Def_U63_TowerLimit
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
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
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Directed

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)
variable [DecidableEq ι]
variable [IsDirectedOrder ι]
variable [Nonempty ι]

/-- **At most one negative square in the limit.** For every finite family of vectors of the limit, the Gram matrix of
`-limForm` has at most one negative eigenvalue. -/
@[blueprint "thm:rh-towerlimit-brandtsystem-limit-card-negeigen-le-one"]
theorem limit_card_negEigen_le_one {m : ℕ} (v : Fin m → S.Lim) :
    ∃ hM : (Matrix.of fun i j => -S.limForm (v i) (v j)).IsHermitian,
      (Finset.univ.filter fun i => hM.eigenvalues i < 0).card ≤ 1 := by p2m_exact_reverting @P2MW.S_RH_TowerLimit_BrandtSystem_limit_card_negEigen_le_one.solution

end

end RH.TowerLimit.BrandtSystem
