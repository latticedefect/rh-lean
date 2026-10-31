-- GENERATED from new-physics/brandt_bridge/BrandtBridge/SymmetricLevels.lean @ 406163015 :: BrandtBridge.Bridge.SymmetricLevels.SymmetricLevelTower.real_on_line
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_SymmetricLevels_SymmetricLevelTower_real_on_line.solution`;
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
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Lattice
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

/-- **A symmetric level is real on the critical line.** -/
theorem _root_.P2MW.S_RH_SymmetricLevels_SymmetricLevelTower_real_on_line.solution (k : ℕ) (t : ℝ) : (T.Ξ k (1 / 2 + t * I)).im = 0 := by
  have hc : starRingEnd ℂ (1 / 2 + t * I) = 1 - (1 / 2 + t * I) := by
    apply Complex.ext <;> norm_num
  have h := T.real_coeffs k (1 / 2 + t * I)
  rw [hc, T.sym] at h
  have him := congrArg Complex.im h
  rw [Complex.conj_im] at him
  linarith

end SymmetricLevelTower

end SymmetricLevels

end

end RH
