-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ForwardZeros.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.strip_limit_of_zeros as RH.CMStrip.strip_limit_of_zeros (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_strip_limit_of_zeros
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH

noncomputable section
open Filter Topology Complex

namespace CMStrip

variable {T : StripTarget}

/-- **O5.1** Limits of level zeros are zeros of `T.L`. -/
@[blueprint "thm:cmstrip-strip-limit-of-zeros"]
theorem strip_limit_of_zeros (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {z : ℕ → ℂ} {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    (hz : Tendsto z atTop (𝓝 ρ)) (hzero : ∀ᶠ n in atTop, (levels (φ n)).F (z n) = 0) :
    T.L ρ = 0 := by p2m_exact_reverting @P2MW.S_RH_CMStrip_strip_limit_of_zeros.solution

end CMStrip

end

end RH
