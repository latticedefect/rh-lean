-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean@20af1c27 (whole file; commit 20af1c27, plans 2026-11-07/natural hodge: TowerLimit) :: RH.TowerLimit.BrandtSystem.limForm_of
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean; laid out at the pin as module Plans.Nov07.TowerLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TowerLimit_BrandtSystem_limForm_of
import Definitions.Def_U63_TowerLimit
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_NaturalHodgeWiring
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Directed

namespace RH.TowerLimit.BrandtSystem

section
open Matrix
open RH.NaturalHodgeWiring RH.BrandtTower
variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)
variable [DecidableEq ι]
variable [IsDirectedOrder ι]

/-- The form of the limit on two vectors of two levels is the Brandt form at any common level. -/
@[blueprint "thm:rh-towerlimit-brandtsystem-limform-of"]
lemma limForm_of (i k j : ι) (hij : i ≤ j) (hkj : k ≤ j) (a : S.G i) (b : S.G k) :
    S.limForm (Module.DirectLimit.of ℝ ι S.G S.f i a) (Module.DirectLimit.of ℝ ι S.G S.f k b) =
      brandtForm (S.B j) (S.f i j hij a) (S.f k j hkj b) := by p2m_exact_reverting @P2MW.S_RH_TowerLimit_BrandtSystem_limForm_of.solution

end

end RH.TowerLimit.BrandtSystem
