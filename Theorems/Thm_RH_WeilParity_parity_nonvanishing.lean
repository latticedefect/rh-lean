-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilParity.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.WeilParity.parity_nonvanishing as RH.WeilParity.parity_nonvanishing (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_WeilParity_parity_nonvanishing
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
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

/-! ## The parity partition function `Z = g + z·h` has `h = 0` -/

/-! ## The thesis's Lee–Yang engine, re-proved, on the parity partition function -/

/-- **The engine on the Weil form:** written `Z = g + w·h` with `g = (Z(1) + Z(−1))/2` and `h = (Z(1) − Z(−1))/2`,
the ratio bound `‖h‖ ≤ ‖g‖` holds (`h = 0`), so `g + w·h ≠ 0` for `‖w‖ < 1` whenever `g ≠ 0`. -/
@[blueprint "thm:weilparity-parity-nonvanishing"]
theorem parity_nonvanishing {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) {w : ℂ} (hw : ‖w‖ < 1)
    (hg : (((parityZ ge go 1 + parityZ ge go (-1)) / 2 : ℝ) : ℂ) ≠ 0) :
    (((parityZ ge go 1 + parityZ ge go (-1)) / 2 : ℝ) : ℂ) +
      w * (((parityZ ge go 1 - parityZ ge go (-1)) / 2 : ℝ) : ℂ) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_WeilParity_parity_nonvanishing.solution

/-! ## What is left: the two sectors -/

end WeilParity

end

end RH
