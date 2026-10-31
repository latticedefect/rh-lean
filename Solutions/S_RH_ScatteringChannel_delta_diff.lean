-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ScatteringChannel.lean @ 406163015 :: BrandtBridge.Bridge.ScatteringChannel.delta_diff
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_ScatteringChannel_delta_diff.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_ScatteringChannel_Dscat_pos'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_ScatteringChannel_Delta
import Theorems.Thm_RH_ScatteringChannel_Dscat_pos
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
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

/-- Difference channel. -/
theorem _root_.P2MW.S_RH_ScatteringChannel_delta_diff.solution (p r : ℝ) (hp : 1 < p) :
    delta p r 1 - delta p r (-1) =
      2*Real.log p*Real.sqrt p*(p-1)*Real.cos (r*Real.log p)/(π*Dscat p r) := by
  have hD := Dscat_pos p r hp
  have hpi : π ≠ 0 := Real.pi_ne_zero
  unfold delta
  field_simp
  ring

end RH.ScatteringChannel
