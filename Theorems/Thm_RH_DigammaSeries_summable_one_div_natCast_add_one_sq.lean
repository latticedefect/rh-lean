-- GENERATED from new-physics/brandt_bridge/BrandtBridge/FreeItems.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.DigammaSeries.summable_one_div_natCast_add_one_sq as RH.DigammaSeries.summable_one_div_natCast_add_one_sq (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_DigammaSeries_summable_one_div_natCast_add_one_sq
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Definitions.Def_RH_DigammaSeries_LogGammaSeq
import Definitions.Def_RH_Ostmann_DensityDigammaTerm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

/-! ## The digamma series on `Re z > 0` (verbatim from PrimeNumberTheoremAnd, Robby Sneiderman) -/

namespace RH.DigammaSeries

open Filter Topology Finset Nat Complex

/-! ## Elementary helper lemmas -/

/-- Summability of the comparison series `∑ 1 / (m + 1) ^ 2`. -/
@[blueprint "thm:digammaseries-summable-one-div-natcast-add-one-sq"]
lemma summable_one_div_natCast_add_one_sq :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by p2m_exact_reverting @P2MW.S_RH_DigammaSeries_summable_one_div_natCast_add_one_sq.solution

/-! ## The complex logarithmic Gamma sequence -/

/-! ## The series on the right half-plane -/

end RH.DigammaSeries

/-! ## The sharp digamma bound on the strip `1/8 ≤ Re z ≤ 3` (verbatim from OpenAI's `Ostmann.ZeroDensity`) -/

namespace RH

noncomputable section

namespace FreeItems

/-! ## Item 1: the conductor term of the level's logarithmic derivative -/

/-! ## Item 3: the archimedean integrand of a test function is integrable -/

end FreeItems

end

end RH
