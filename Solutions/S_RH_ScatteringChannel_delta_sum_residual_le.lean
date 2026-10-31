-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ScatteringChannel.lean @ 406163015 :: BrandtBridge.Bridge.ScatteringChannel.delta_sum_residual_le
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_ScatteringChannel_delta_sum_residual_le.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_ScatteringChannel_Dscat_ge', 'RH_ScatteringChannel_Dscat_pos', 'RH_ScatteringChannel_delta_sum'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_ScatteringChannel_Delta
import Theorems.Thm_RH_ScatteringChannel_Dscat_ge
import Theorems.Thm_RH_ScatteringChannel_Dscat_pos
import Theorems.Thm_RH_ScatteringChannel_delta_sum
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from ScatteringChannel.lean
open Real Filter Topology

namespace RH.ScatteringChannel

theorem _root_.P2MW.S_RH_ScatteringChannel_delta_sum_residual_le.solution (p r : ℝ) (hp : 1 < p) :
    |delta p r 1 + delta p r (-1) + 2*Real.log p/π| ≤ 2*Real.log p*(p+1)/(π*(p-1)^2) := by
  have hp0 : 0 < p - 1 := by linarith
  have hL : 0 ≤ Real.log p := Real.log_nonneg hp.le
  have hpi : 0 < π := Real.pi_pos
  have hD := Dscat_pos p r hp
  have hDge := Dscat_ge p r hp.le
  have hD' : Dscat p r = p^2 - 2*p*Real.cos (2*(r*Real.log p)) + 1 := rfl
  have e : delta p r 1 + delta p r (-1) + 2*Real.log p/π =
      Real.log p / (π*Dscat p r) * (2 - 2*p*Real.cos (2*(r*Real.log p))) := by
    rw [delta_sum p r hp]
    field_simp
    rw [hD']
    ring_nf
  rw [e]
  have hK : 0 ≤ Real.log p / (π*Dscat p r) := by positivity
  rw [abs_mul, abs_of_nonneg hK]
  have hc := Real.abs_cos_le_one (2*(r*Real.log p))
  have hb : |2 - 2*p*Real.cos (2*(r*Real.log p))| ≤ 2*(p+1) := by
    rw [abs_le]
    have := abs_le.1 hc
    constructor <;> nlinarith [this.1, this.2]
  have hK2 : Real.log p / (π*Dscat p r) ≤ Real.log p / (π*(p-1)^2) :=
    div_le_div_of_nonneg_left hL (by positivity) (by nlinarith)
  calc _ ≤ Real.log p / (π*(p-1)^2) * (2*(p+1)) :=
        mul_le_mul hK2 hb (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

end RH.ScatteringChannel
