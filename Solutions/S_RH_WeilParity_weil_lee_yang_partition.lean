-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilParity.lean @ 406163015 :: BrandtBridge.Bridge.WeilParity.weil_lee_yang_partition
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_WeilParity_weil_lee_yang_partition.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_WeilParity_conv_smul_smul', 'RH_WeilParity_weil_parity_split'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Theorems.Thm_RH_WeilParity_conv_smul_smul
import Theorems.Thm_RH_WeilParity_weil_parity_split
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from WeilParity.lean
namespace RH

noncomputable section
open MeasureTheory Complex
open scoped ContDiff

namespace WeilParity

/-! ## The Weil distribution, prime side -/

/-! ## The Weil distribution is even -/

/-! ## Convolution squares and their parity -/

/-! ## The parity partition function `Z = g + z·h` has `h = 0` -/

/-- **The thesis's `weil_is_lee_yang_partition`, as a theorem:** `Z(z) = W(g_e ⋆ g̃_e + z²·g_o ⋆ g̃_o)`, an even
function of `z`. -/
theorem _root_.P2MW.S_RH_WeilParity_weil_lee_yang_partition.solution {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) (z : ℝ) :
    parityZ ge go z = weil (fun u => conv ge ge u + z ^ 2 * conv go go u) := by
  unfold parityZ
  have hzo : Continuous fun y => z * go y := continuous_const.mul ho
  have hzoc : HasCompactSupport fun y => z * go y := hoc.mul_left
  have hzodd : ∀ u, z * go (-u) = -(z * go u) := fun u => by rw [hodd]; ring
  rw [weil_parity_split he hec heven hzo hzoc hzodd]
  simp only [conv_smul_smul]

/-! ## The thesis's Lee–Yang engine, re-proved, on the parity partition function -/

/-! ## What is left: the two sectors -/

end WeilParity

end

end RH
