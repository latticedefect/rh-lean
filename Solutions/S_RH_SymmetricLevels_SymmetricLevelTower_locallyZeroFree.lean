-- GENERATED from new-physics/brandt_bridge/BrandtBridge/SymmetricLevels.lean @ 406163015 :: BrandtBridge.Bridge.SymmetricLevels.SymmetricLevelTower.locallyZeroFree
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_SymmetricLevels_SymmetricLevelTower_locallyZeroFree.solution`;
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
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from SymmetricLevels.lean
namespace RH

noncomputable section
open Filter Topology Complex

namespace SymmetricLevels
open PhotonSector PhotonRenorm

namespace SymmetricLevelTower

variable (T : SymmetricLevelTower)

/-- **Each compact part of `Re s > ½` is eventually zero-free.** -/
theorem _root_.P2MW.S_RH_SymmetricLevels_SymmetricLevelTower_locallyZeroFree.solution : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, T.Ξ k z ≠ 0 := by
  intro K hKU hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun z : ℂ => z.im) Complex.continuous_im.continuousOn
  filter_upwards [T.H_tendsto.eventually_gt_atTop B] with k hk z hz h0
  have hzim : |z.im| < T.H k := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hB z hz) hk
  have hre := T.visible_on_line k z hzim h0
  have hU : (1 / 2 : ℝ) < z.re := hKU hz
  linarith

end SymmetricLevelTower

end SymmetricLevels

end

end RH
