-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilParity.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.WeilParity.conv_square_blocks as RH.WeilParity.conv_square_blocks (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_WeilParity_conv_square_blocks
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH

noncomputable section
open MeasureTheory Complex
open scoped ContDiff

namespace WeilParity

/-! ## The Weil distribution, prime side -/

/-! ## The Weil distribution is even -/

/-! ## Convolution squares and their parity -/

/-- The four parity blocks of the convolution square. -/
@[blueprint "thm:weilparity-conv-square-blocks"]
theorem conv_square_blocks {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (ho : Continuous go) (hoc : HasCompactSupport go) (u : ℝ) :
    conv (fun y => ge y + go y) (fun y => ge y + go y) u =
      (conv ge ge u + conv go go u) + (conv ge go u + conv go ge u) := by p2m_exact_reverting @P2MW.S_RH_WeilParity_conv_square_blocks.solution

/-! ## The parity partition function `Z = g + z·h` has `h = 0` -/

/-! ## The thesis's Lee–Yang engine, re-proved, on the parity partition function -/

/-! ## What is left: the two sectors -/

end WeilParity

end

end RH
