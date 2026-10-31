-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilParity.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.WeilParity.riemannHypothesis_of_sectors as RH.WeilParity.riemannHypothesis_of_sectors (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_WeilParity_riemannHypothesis_of_sectors
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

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

/-! ## What is left: the two sectors -/

/-- **RH from the two sectors**, through Weil's criterion. The inputs are named: `WeilCriterion` (Weil 1952),
`ArchIntegrable` of convolution squares (classical), and the two sector positivities, which together are Weil
positivity (`sectors_of_weilPositive`), i.e. RH-strength. -/
@[blueprint "thm:weilparity-riemannhypothesis-of-sectors"]
theorem riemannHypothesis_of_sectors (hW : WeilCriterion)
    (harch : ∀ g : ℝ → ℝ, IsTest g → ArchIntegrable (conv g g))
    (heven : EvenSectorPositive) (hodd : OddSectorPositive) : RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_WeilParity_riemannHypothesis_of_sectors.solution

end WeilParity

end

end RH
