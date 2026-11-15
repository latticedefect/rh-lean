-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean@20af1c27 (whole file; commit 20af1c27, plans 2026-11-07/natural hodge: TowerLimit) :: RH.TowerLimit.BrandtSystem.photonLim_pos
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean; laid out at the pin as module Plans.Nov07.TowerLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TowerLimit_BrandtSystem_photonLim_pos
import Definitions.Def_U63_TowerLimit
import Definitions.Def_RH_BrandtTower_Tower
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
variable [Nonempty ι]

/-- **The photon has positive square in the limit.** -/
@[blueprint "thm:rh-towerlimit-brandtsystem-photonlim-pos"]
theorem photonLim_pos : 0 < S.limForm S.photonLim S.photonLim := by p2m_exact_reverting @P2MW.S_RH_TowerLimit_BrandtSystem_photonLim_pos.solution

end

end RH.TowerLimit.BrandtSystem
