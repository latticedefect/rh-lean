-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripTendsto.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.F_sub_L_eq as RH.CMStrip.F_sub_L_eq (proof cut at `:=`, `by sorry`).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_F_sub_L_eq
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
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

/-- **Level-wise error formula.** `F − L` is the small-`t` part of the lattice Mellin integral plus the
two tails (the main sum past the window, and the dual sum). -/
@[blueprint "thm:strip-f-sub-l-eq"]
lemma F_sub_L_eq (Lv : StripLevel T) (hc : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hN1 : 1 ≤ Lv.N)
    (ha : ∀ n, ‖T.a n‖ ≤ 1 * (n : ℝ) ^ 2)
    {s : ℂ} (hs : 0 < s.re) :
    Lv.F s - T.L s =
      (-(∫ t in Set.Ioc (0 : ℝ) 1, theta (T.a) Lv.q t *
          (t : ℂ) ^ (s - 1)) +
        ((∫ t in Set.Ioi (1 : ℝ), theta (diffCoeff Lv) Lv.q t * (t : ℂ) ^ (s - 1)) -
          ∫ t in Set.Ioi (1 : ℝ), theta Lv.D Lv.q t * (t : ℂ) ^ (1 - s)) / 6) /
      (((scale Lv.q : ℝ) : ℂ) ^ s * Complex.Gamma s) := by p2m_exact_reverting @P2MW.S_RH_CMStrip_F_sub_L_eq.solution

/-! ### The sequence of levels -/

end CMStrip

end

end RH
