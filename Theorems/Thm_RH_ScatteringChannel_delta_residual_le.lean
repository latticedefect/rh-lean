-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ScatteringChannel.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.ScatteringChannel.delta_residual_le as RH.ScatteringChannel.delta_residual_le (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_ScatteringChannel_delta_residual_le
import Definitions.Def_RH_ScatteringChannel_Delta
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

open Real Filter Topology

namespace RH.ScatteringChannel

@[blueprint "thm:scatteringchannel-delta-residual-le"]
theorem delta_residual_le (p r sgn : ℝ) (hp : 4 ≤ p) (hsgn : |sgn| = 1) :
    |delta p r sgn + Real.log p / π| ≤ 3 * Real.log p / (π * Real.sqrt p) := by p2m_exact_reverting @P2MW.S_RH_ScatteringChannel_delta_residual_le.solution

end RH.ScatteringChannel
