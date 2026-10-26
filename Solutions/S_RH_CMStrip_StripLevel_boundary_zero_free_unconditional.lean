-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LeftEdge.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.boundary_zero_free_unconditional
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_boundary_zero_free_unconditional.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripLevel_Aleft_le', 'RH_CMStrip_StripLevel_boundary_zero_free', 'RH_CMStrip_StripLevel_hleft_of_le'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 2 (gen.py --units unit2,unit3 --wave 2).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_CMStrip_Window
import Definitions.Def_RH_CMStrip_Lam
import Definitions.Def_RH_CMStrip_Qlevel
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_CMStrip_Rmaj
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_CMStrip_LevelArith
import Definitions.Def_RH_CMStrip_ZerosIn
import Definitions.Def_RH_CMStrip_Aleft
import Theorems.Thm_RH_CMStrip_StripLevel_Aleft_le
import Theorems.Thm_RH_CMStrip_StripLevel_boundary_zero_free
import Theorems.Thm_RH_CMStrip_StripLevel_hleft_of_le
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from LeftEdge.lean
namespace RH

noncomputable section
open Filter Topology Complex MeasureTheory intervalIntegral
open scoped Real

namespace CMStrip
open WeilWindow CMWindow Theta
open RH.ArgumentPrinciple

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-! ### 0. A first nonzero dual index exists -/

/-! ### 1. The remainder `R` tends to `0` -/

/-! ### 2. `Λ ≠ 0` far to the left -/

/-! ### 3. The explicit formula without `hleft` -/

/-- The unconditional zero-freeness of the whole boundary. -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_boundary_zero_free_unconditional.solution {a b T : ℝ} (ha : a ≤ Aleft L) (hb : 7 / 2 ≤ b) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0) :
    ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0 :=
  boundary_zero_free L (by linarith [Aleft_le L]) hb hT hhor (hleft_of_le L ha T)

end StripLevel

end CMStrip
end
end RH
