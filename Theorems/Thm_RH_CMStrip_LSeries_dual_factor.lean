-- GENERATED from new-physics/brandt_bridge/BrandtBridge/DualConductor.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.LSeries_dual_factor as RH.CMStrip.LSeries_dual_factor (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_LSeries_dual_factor
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_DualR
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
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

/-- **Item 5.** The dual's Dirichlet series factors through its first nonzero term. -/
@[blueprint "thm:cmstrip-lseries-dual-factor"]
theorem LSeries_dual_factor (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hbelow : ∀ n < N₀, L.D n = 0) {w : ℂ} (hw : 5 / 2 < w.re) :
    LSeries L.D w = L.D N₀ * (N₀ : ℂ) ^ (-w) * (1 + R L N₀ w) := by p2m_exact_reverting @P2MW.S_RH_CMStrip_LSeries_dual_factor.solution

end CMStrip

end

end RH
