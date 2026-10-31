-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ScatteringChannel.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.ScatteringChannel.key_ineq as RH.ScatteringChannel.key_ineq (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_ScatteringChannel_key_ineq
import Definitions.Def_RH_ScatteringChannel_Delta
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

open Real Filter Topology

namespace RH.ScatteringChannel

/-- Elementary key inequality for `p ≥ 4`. -/
@[blueprint "thm:scatteringchannel-key-ineq"]
theorem key_ineq (p : ℝ) (hp : 4 ≤ p) :
    Real.sqrt p * (2*Real.sqrt p*(p-1) + 2*p + 2) ≤ 6*(p-1)^2 := by p2m_exact_reverting @P2MW.S_RH_ScatteringChannel_key_ineq.solution

end RH.ScatteringChannel
