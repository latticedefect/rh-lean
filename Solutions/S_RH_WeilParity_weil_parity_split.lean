-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilParity.lean @ 406163015 :: BrandtBridge.Bridge.WeilParity.weil_parity_split
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_WeilParity_weil_parity_split.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_WeilParity_conv_continuous', 'RH_WeilParity_conv_even_odd', 'RH_WeilParity_conv_hasCompactSupport', 'RH_WeilParity_conv_odd_even', 'RH_WeilParity_conv_square_blocks', 'RH_WeilParity_weil_add_odd'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Theorems.Thm_RH_WeilParity_conv_continuous
import Theorems.Thm_RH_WeilParity_conv_even_odd
import Theorems.Thm_RH_WeilParity_conv_hasCompactSupport
import Theorems.Thm_RH_WeilParity_conv_odd_even
import Theorems.Thm_RH_WeilParity_conv_square_blocks
import Theorems.Thm_RH_WeilParity_weil_add_odd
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

/-- **The cross-parity coupling of the Weil form is zero:** `W(g ⋆ g̃) = W(g_e ⋆ g̃_e + g_o ⋆ g̃_o)`. -/
theorem _root_.P2MW.S_RH_WeilParity_weil_parity_split.solution {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) :
    weil (conv (fun y => ge y + go y) (fun y => ge y + go y)) =
      weil (fun u => conv ge ge u + conv go go u) := by
  have hsq : conv (fun y => ge y + go y) (fun y => ge y + go y) =
      fun u => (conv ge ge u + conv go go u) + (conv ge go u + conv go ge u) :=
    funext (conv_square_blocks he hec ho hoc)
  rw [hsq]
  apply weil_add_odd
  · exact (conv_continuous he hec he).add (conv_continuous ho hoc ho)
  · exact (conv_hasCompactSupport hec hec).add (conv_hasCompactSupport hoc hoc)
  · exact (conv_continuous he hec ho).add (conv_continuous ho hoc he)
  · exact (conv_hasCompactSupport hec hoc).add (conv_hasCompactSupport hoc hec)
  · intro u
    rw [conv_even_odd heven hodd, conv_odd_even hodd heven]
    ring

/-! ## The parity partition function `Z = g + z·h` has `h = 0` -/

/-! ## The thesis's Lee–Yang engine, re-proved, on the parity partition function -/

/-! ## What is left: the two sectors -/

end WeilParity

end

end RH
