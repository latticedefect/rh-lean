-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ForwardZeros.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.strip_zeros_light_up as RH.CMStrip.strip_zeros_light_up (proof cut at `:=`, `by sorry`).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_strip_zeros_light_up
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

namespace RH

noncomputable section
open Filter Topology Complex

namespace CMStrip

variable {T : StripTarget}

/-- **O5.2** Every zero of `T.L` in `Re s > ½` is lit by zeros of the levels, within any `ε`, frequently in `k`
(Hurwitz; `T.L` is not identically zero on the half-plane since `T.L 2 ≠ 0`, the hypothesis `hL2`; for an
L-function it holds because the Euler product converges at `2`). -/
@[blueprint "thm:strip-zeros-light-up"]
theorem strip_zeros_light_up (hL2 : T.L 2 ≠ 0) (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) (hLρ : T.L ρ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ∃ z, dist z ρ < ε ∧ (levels k).F z = 0 := by p2m_exact_reverting @P2MW.S_RH_CMStrip_strip_zeros_light_up.solution

end CMStrip

end

end RH
