-- GENERATED from new-physics/brandt_bridge/BrandtBridge/DualConductor.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.completed_dual_eq_LSeries as RH.CMStrip.completed_dual_eq_LSeries (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_completed_dual_eq_LSeries
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_DualR
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace CMStrip
open CMWindow Theta

variable {T : StripTarget}

/-- **Item 3.** On `Re s < −1/2` the completed function is the dual's Dirichlet series. -/
@[blueprint "thm:cmstrip-completed-dual-eq-lseries"]
theorem completed_dual_eq_LSeries (L : StripLevel T) {s : ℂ} (hs : s.re < -1 / 2) :
    completed L.coeff L.D L.q s =
      -((((Real.sqrt L.q / (2 * π) : ℝ) : ℂ) ^ (2 - s)) * Complex.Gamma (2 - s) *
        LSeries L.D (2 - s)) := by p2m_exact_reverting @P2MW.S_RH_CMStrip_completed_dual_eq_LSeries.solution

end CMStrip

end

end RH
