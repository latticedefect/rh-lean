-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean@20af1c27 (whole file; commit 20af1c27, plans 2026-11-07/natural hodge: TowerLimit) :: RH.TowerLimit.BrandtSystem.limit_hodgeHyp
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean; laid out at the pin as module Plans.Nov07.TowerLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TowerLimit_BrandtSystem_limit_hodgeHyp
import Definitions.Def_U63_TowerLimit
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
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

/-- **The limit has the Hodge hypothesis for its photon**: no vector of the limit orthogonal to the photon has positive
square. With `photonLim_pos`, the limit has exactly one positive direction. -/
@[blueprint "thm:rh-towerlimit-brandtsystem-limit-hodgehyp"]
theorem limit_hodgeHyp : RH.WeilCS.HodgeHyp S.limForm S.photonLim := by p2m_exact_reverting @P2MW.S_RH_TowerLimit_BrandtSystem_limit_hodgeHyp.solution

end

end RH.TowerLimit.BrandtSystem
