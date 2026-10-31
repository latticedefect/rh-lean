-- GENERATED from new-physics/brandt_bridge/BrandtBridge/SymmetricLevels.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.SymmetricLevels.SymmetricLevelTower.zero_quadruple as RH.SymmetricLevels.SymmetricLevelTower.zero_quadruple (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_SymmetricLevels_SymmetricLevelTower_zero_quadruple
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_RH_DualCancel_Coeffs
import Definitions.Def_RH_PhotonSector_PhotonTower
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_PhotonRenorm_E
import Definitions.Def_RH_PhotonRenorm_Ward
import Definitions.Def_RH_PhotonRenorm_Lstar
import Definitions.Def_RH_PhotonRenorm_RenormalizedTower
import Definitions.Def_RH_SymmetricLevels_SymmetricLevelTower
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology Complex

namespace SymmetricLevels
open PhotonSector PhotonRenorm

namespace SymmetricLevelTower

variable (T : SymmetricLevelTower)

/-- **Off-line zeros come in fours.** -/
@[blueprint "thm:symmetriclevels-symmetricleveltower-zero-quadruple"]
theorem zero_quadruple (k : ℕ) {s : ℂ} (hs : T.Ξ k s = 0) :
    T.Ξ k (1 - s) = 0 ∧ T.Ξ k (starRingEnd ℂ s) = 0 ∧ T.Ξ k (1 - starRingEnd ℂ s) = 0 := by p2m_exact_reverting @P2MW.S_RH_SymmetricLevels_SymmetricLevelTower_zero_quadruple.solution

end SymmetricLevelTower

end SymmetricLevels

end

end RH
