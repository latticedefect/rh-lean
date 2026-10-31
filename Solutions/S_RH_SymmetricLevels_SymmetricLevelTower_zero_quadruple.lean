-- GENERATED from new-physics/brandt_bridge/BrandtBridge/SymmetricLevels.lean @ 406163015 :: BrandtBridge.Bridge.SymmetricLevels.SymmetricLevelTower.zero_quadruple
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_SymmetricLevels_SymmetricLevelTower_zero_quadruple.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_RH_DualCancel_Coeffs
import Definitions.Def_RH_PhotonSector_PhotonTower
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_PhotonRenorm_E
import Definitions.Def_RH_PhotonRenorm_Ward
import Definitions.Def_RH_PhotonRenorm_Lstar
import Definitions.Def_RH_PhotonRenorm_RenormalizedTower
import Definitions.Def_RH_SymmetricLevels_SymmetricLevelTower
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from SymmetricLevels.lean
namespace RH

noncomputable section
open Filter Topology Complex

namespace SymmetricLevels
open PhotonSector PhotonRenorm

namespace SymmetricLevelTower

variable (T : SymmetricLevelTower)

/-- **Off-line zeros come in fours.** -/
theorem _root_.P2MW.S_RH_SymmetricLevels_SymmetricLevelTower_zero_quadruple.solution (k : ℕ) {s : ℂ} (hs : T.Ξ k s = 0) :
    T.Ξ k (1 - s) = 0 ∧ T.Ξ k (starRingEnd ℂ s) = 0 ∧ T.Ξ k (1 - starRingEnd ℂ s) = 0 := by
  have h2 : T.Ξ k (starRingEnd ℂ s) = 0 := by rw [T.real_coeffs, hs, map_zero]
  exact ⟨by rw [T.sym, hs], h2, by rw [T.sym, h2]⟩

end SymmetricLevelTower

end SymmetricLevels

end

end RH
