-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ScatteringChannel.lean @ 406163015 :: BrandtBridge.Bridge.ScatteringChannel.Dscat_pos
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_ScatteringChannel_Dscat_pos.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_ScatteringChannel_Dscat_ge'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_ScatteringChannel_Delta
import Theorems.Thm_RH_ScatteringChannel_Dscat_ge
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Basic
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

-- ---- from ScatteringChannel.lean
open Real Filter Topology

namespace RH.ScatteringChannel

theorem _root_.P2MW.S_RH_ScatteringChannel_Dscat_pos.solution (p r : ℝ) (hp : 1 < p) : 0 < Dscat p r := by
  have h := Dscat_ge p r hp.le
  have : 0 < (p-1)^2 := by have : 0 < p - 1 := by linarith
                           positivity
  linarith

end RH.ScatteringChannel
