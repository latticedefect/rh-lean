-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripTendsto.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_CMStrip_StripTendsto: scale, diffCoeff, tailConst, LogWindow.
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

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

/-- The scale `X = √q/2π`, so that `e^{−2πnt/√q} = e^{−nt/X}`. -/
def scale (q : ℝ) : ℝ := Real.sqrt q / (2 * π)

/-! ### The target's theta function: Mellin transform, small-`t` behaviour -/

/-- The coefficient difference `S − 6a`: it vanishes on the window and grows at most like `12 n²`. -/
def diffCoeff (Lv : StripLevel T) (n : ℕ) : ℂ :=
  Lv.coeff n - 6 * T.a n

/-- The exponential-power integral appearing in the tail bounds. -/
def tailConst (R : ℝ) : ℝ := ∫ t in Set.Ioi (1 : ℝ), t ^ R * Real.exp (-(1 / 4) * t)

/-! ### The sequence of levels -/

/-- **Logarithmic window.** The window outgrows `√q` by a logarithm: `q^m e^{−N/√q} → 0` for every `m`
(equivalently `N/(√q log q) → ∞`; see `logWindow_of_div_log`). This is what the dual estimate needs:
the weaker `N/√q → ∞` alone does not beat the polynomial size `q^{O(1)}` of the dual tail. -/
def LogWindow (levels : ℕ → StripLevel T) : Prop :=
  ∀ m : ℕ, Tendsto (fun k => (levels k).q ^ m *
    Real.exp (-(((levels k).N : ℝ) / Real.sqrt (levels k).q))) atTop (𝓝 0)

end CMStrip

end

end RH
