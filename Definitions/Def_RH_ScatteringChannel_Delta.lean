-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ScatteringChannel.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_ScatteringChannel_Delta: Dscat, delta.
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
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

open Real Filter Topology

namespace RH.ScatteringChannel

/-- `D(r) = p² − 2p cos(2 r log p) + 1`. -/
noncomputable def Dscat (p r : ℝ) : ℝ := p^2 - 2*p*Real.cos (2*(r*Real.log p)) + 1

/-- `δ_p^±(r)`, with `sgn = ±1`. -/
noncomputable def delta (p r : ℝ) (sgn : ℝ) : ℝ :=
  Real.log p / (2*π*Dscat p r) *
    (sgn*2*Real.sqrt p*(p-1)*Real.cos (r*Real.log p) - 2*p*(p - Real.cos (2*(r*Real.log p))))

end RH.ScatteringChannel
