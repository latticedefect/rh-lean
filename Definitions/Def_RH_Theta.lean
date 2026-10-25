-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Theta.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_Theta: theta, completed.
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Theta

/-- The theta function of coefficients `a` at level `q`: `θ_a(t) = Σ_n a(n) e^{−2πnt/√q}`. -/
def theta (a : ℕ → ℂ) (q t : ℝ) : ℂ := ∑' n : ℕ, a n * (Real.exp (-2 * π * n * t / Real.sqrt q) : ℝ)

/-- The completed function by the split Mellin integral: `∫_1^∞ θ_S t^{s−1} − ∫_1^∞ θ_D t^{1−s}`. -/
def completed (S D : ℕ → ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  (∫ t in Set.Ioi (1 : ℝ), theta S q t * (t : ℂ) ^ (s - 1)) -
    ∫ t in Set.Ioi (1 : ℝ), theta D q t * (t : ℂ) ^ (1 - s)

/-! ### Auxiliary analysis of the theta functions and the split Mellin integral -/

end Theta

end

end RH
