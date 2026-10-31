-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ScatteringChannel.lean @ 406163015 :: BrandtBridge.Bridge.ScatteringChannel.delta_residual_le
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_ScatteringChannel_delta_residual_le.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_ScatteringChannel_Dscat_ge', 'RH_ScatteringChannel_Dscat_pos', 'RH_ScatteringChannel_delta_add_eq', 'RH_ScatteringChannel_key_ineq'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_ScatteringChannel_Delta
import Theorems.Thm_RH_ScatteringChannel_Dscat_ge
import Theorems.Thm_RH_ScatteringChannel_Dscat_pos
import Theorems.Thm_RH_ScatteringChannel_delta_add_eq
import Theorems.Thm_RH_ScatteringChannel_key_ineq
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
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
import Mathlib.Analysis.Real.Sqrt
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

theorem _root_.P2MW.S_RH_ScatteringChannel_delta_residual_le.solution (p r sgn : ℝ) (hp : 4 ≤ p) (hsgn : |sgn| = 1) :
    |delta p r sgn + Real.log p / π| ≤ 3 * Real.log p / (π * Real.sqrt p) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p - 1 := by linarith
  have hL : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have hpi : 0 < π := Real.pi_pos
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 (by linarith)
  have hD := Dscat_pos p r hp1
  have hDge := Dscat_ge p r hp1.le
  rw [delta_add_eq p r sgn hp1]
  set B := sgn*2*Real.sqrt p*(p-1)*Real.cos (r*Real.log p)
          - 2*p*Real.cos (2*(r*Real.log p)) + 2 with hB
  have hBb : |B| ≤ 2*Real.sqrt p*(p-1) + 2*p + 2 := by
    have h1 : |sgn*2*Real.sqrt p*(p-1)*Real.cos (r*Real.log p)| ≤ 2*Real.sqrt p*(p-1) := by
      rw [abs_mul, show sgn*2*Real.sqrt p*(p-1) = sgn*(2*Real.sqrt p*(p-1)) by ring, abs_mul, hsgn,
        abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt p*(p-1))]
      have := Real.abs_cos_le_one (r*Real.log p)
      nlinarith [(by positivity : 0 ≤ 2*Real.sqrt p*(p-1))]
    have h2 : |2*p*Real.cos (2*(r*Real.log p))| ≤ 2*p := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2*p)]
      have := Real.abs_cos_le_one (2*(r*Real.log p))
      nlinarith
    have := abs_le.1 h1
    have := abs_le.1 h2
    rw [abs_le]; constructor <;> nlinarith [abs_le.1 h1, abs_le.1 h2]
  have hK : 0 ≤ Real.log p / (2*π*Dscat p r) := by positivity
  rw [abs_mul, abs_of_nonneg hK]
  have hK2 : Real.log p / (2*π*Dscat p r) ≤ Real.log p / (2*π*(p-1)^2) :=
    div_le_div_of_nonneg_left hL (by positivity) (by nlinarith)
  have hBn : 0 ≤ 2*Real.sqrt p*(p-1) + 2*p + 2 := by positivity
  calc Real.log p / (2*π*Dscat p r) * |B|
      ≤ Real.log p / (2*π*(p-1)^2) * (2*Real.sqrt p*(p-1) + 2*p + 2) :=
        mul_le_mul hK2 hBb (abs_nonneg _) (by positivity)
    _ ≤ 3 * Real.log p / (π * Real.sqrt p) := by
        have key := key_ineq p hp
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left key (mul_nonneg hL hpi.le)
        nlinarith

end RH.ScatteringChannel
