-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripTendsto.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.norm_F_sub_L_le as RH.CMStrip.norm_F_sub_L_le (proof cut at `:=`, `by sorry`).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_norm_F_sub_L_le
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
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

/-! ### The target's theta function: Mellin transform, small-`t` behaviour -/

/-- **Level-wise error bound.** -/
@[blueprint "thm:strip-norm-f-sub-l-le"]
lemma norm_F_sub_L_le (Lv : StripLevel T) (hc : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hy : scale Lv.q ≤ Lv.N)
    (ha : ∀ n, ‖T.a n‖ ≤ 1 * (n : ℝ) ^ 2)
    {C τ₀ : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : ℝ, 0 < x → x ≤ τ₀ → ‖(T.pair).f x‖ ≤ C * x)
    (hτ : 2 / Real.sqrt Lv.q ≤ τ₀)
    {s : ℂ} (hs : 0 < s.re) {R G : ℝ} (hR : 1 ≤ R) (hsR : s.re ≤ R + 1)
    (hG : ‖(Complex.Gamma s)⁻¹‖ ≤ G) :
    ‖Lv.F s - T.L s‖ ≤
      G * (C * (2 / Real.sqrt Lv.q) / 6 +
        480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R)) := by p2m_exact_reverting @P2MW.S_RH_CMStrip_norm_F_sub_L_le.solution

/-! ### The sequence of levels -/

end CMStrip

end

end RH
