-- GENERATED from new-physics/brandt_bridge/BrandtBridge/DualConductor.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.gamma_pair_shift as RH.CMStrip.gamma_pair_shift (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_gamma_pair_shift
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_DualR
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace CMStrip
open CMWindow Theta

variable {T : StripTarget}

/-- **Item 7.** `Γ(2−s) = (1−s) Γ(1−s)`. -/
@[blueprint "thm:cmstrip-gamma-pair-shift"]
theorem gamma_pair_shift (s : ℂ) (h : 1 - s ≠ 0 ∧ ∀ m : ℕ, 1 - s ≠ -m) :
    Complex.Gamma (2 - s) = (1 - s) * Complex.Gamma (1 - s) := by p2m_exact_reverting @P2MW.S_RH_CMStrip_gamma_pair_shift.solution

end CMStrip

end

end RH
