-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripTendsto.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.strip_tendsto_of_log as RH.CMStrip.strip_tendsto_of_log (proof cut at `:=`, `by sorry`).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_strip_tendsto_of_log
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace CMStrip
open CMWindow Theta

variable {T : StripTarget}

/-! ### Helpers: the scale `X = √q/2π`, and the tail of a theta function

For `t ≥ 1`, a theta function `θ_b` whose coefficients vanish below `N` and grow at most like `n²`
is at most `160·B·X³·e^{−Nt/(2X)}`. -/

/-! ### The target's theta function: Mellin transform, small-`t` behaviour -/

/-! ### The sequence of levels -/

/-- **The strip connection, with a logarithmic window.** The levels' continued evolutions converge to
`T.L` locally uniformly on `Re s > ½` (in fact the proof works on all of `Re s > 0`), provided the
windows outgrow `√q` by a logarithm (`LogWindow`: `q^m e^{−N/√q} → 0` for all `m`, e.g.
`N/(√q log q) → ∞`; for the CM levels `N/√q ≈ √p/|D|`, which is polynomial in `q`).

Proof: `F − L = −R + (M_b − M_D)/6` over `X^s Γ(s)` (`F_sub_L_eq`), where `R` is the small-`t` part of
the lattice Mellin integral, `O(1/√q)` since the target's theta function is `O(x)`
as `x → 0`; `M_b` is the main sum past the window and `M_D` the dual sum, both bounded by
`X³ e^{−N/4X}` times a constant (`norm_integral_theta_le`). -/
@[blueprint "thm:strip-tendsto-of-log"]
theorem strip_tendsto_of_log (levels : ℕ → StripLevel T)
    (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hN : Tendsto (fun k => ((levels k).N : ℝ) / Real.sqrt (levels k).q) atTop atTop)
    (hlog : LogWindow levels) :
    TendstoLocallyUniformlyOn (fun k => (levels k).F) (T.L) atTop {s : ℂ | 1 / 2 < s.re} := by p2m_exact_reverting @P2MW.S_RH_CMStrip_strip_tendsto_of_log.solution

end CMStrip

end

end RH
