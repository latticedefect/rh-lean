-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ScatteringChannel.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.ScatteringChannel.delta_add_eq as RH.ScatteringChannel.delta_add_eq (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_ScatteringChannel_delta_add_eq
import Definitions.Def_RH_ScatteringChannel_Delta
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

open Real Filter Topology

namespace RH.ScatteringChannel

@[blueprint "thm:scatteringchannel-delta-add-eq"]
theorem delta_add_eq (p r sgn : ℝ) (hp : 1 < p) :
    delta p r sgn + Real.log p / π =
      Real.log p / (2*π*Dscat p r) *
        (sgn*2*Real.sqrt p*(p-1)*Real.cos (r*Real.log p)
          - 2*p*Real.cos (2*(r*Real.log p)) + 2) := by p2m_exact_reverting @P2MW.S_RH_ScatteringChannel_delta_add_eq.solution

end RH.ScatteringChannel
