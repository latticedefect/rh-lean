-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripTendsto.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.theta_a_eq as RH.CMStrip.theta_a_eq (proof cut at `:=`, `by sorry`).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_theta_a_eq
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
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

/-- `θ_a(t) = f(2t/√q)/6` where `f` is the target's theta function `T.pair.f`. -/
@[blueprint "thm:strip-theta-a-eq"]
lemma theta_a_eq (T : StripTarget) {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    theta (T.a) q t =
      (6 : ℂ)⁻¹ * (T.pair).f (2 / Real.sqrt q * t) := by p2m_exact_reverting @P2MW.S_RH_CMStrip_theta_a_eq.solution

/-! ### The sequence of levels -/

end CMStrip

end

end RH
