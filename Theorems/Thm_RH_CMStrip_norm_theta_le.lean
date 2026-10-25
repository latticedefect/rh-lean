-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripTendsto.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.norm_theta_le as RH.CMStrip.norm_theta_le (proof cut at `:=`, `by sorry`).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_norm_theta_le
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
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

/-! ### Helpers: the scale `X = √q/2π`, and the tail of a theta function

For `t ≥ 1`, a theta function `θ_b` whose coefficients vanish below `N` and grow at most like `n²`
is at most `160·B·X³·e^{−Nt/(2X)}`. -/

/-- **Pointwise tail bound.** For `t ≥ 1`: a theta function with coefficients vanishing below `N` and
bounded by `B n²` is at most `160·B·X³·e^{−Nt/(2X)}`. -/
@[blueprint "thm:strip-norm-theta-le"]
lemma norm_theta_le {b : ℕ → ℂ} {B : ℝ} {N : ℕ} {q t : ℝ} (hq : 0 < q) (hX : 1 ≤ scale q)
    (ht : 1 ≤ t) (hB : 0 ≤ B) (hbN : ∀ n, n < N → b n = 0)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2) :
    ‖theta b q t‖ ≤ 160 * B * scale q ^ 3 * Real.exp (-((N : ℝ) * t / (2 * scale q))) := by p2m_exact_reverting @P2MW.S_RH_CMStrip_norm_theta_le.solution

/-! ### The target's theta function: Mellin transform, small-`t` behaviour -/

/-! ### The sequence of levels -/

end CMStrip

end

end RH
