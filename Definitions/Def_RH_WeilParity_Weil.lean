-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilParity.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_WeilParity_Weil: poleTerm, primeTerm, digammaC, cosTransform, archWeight, archTerm, weil.
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH

noncomputable section
open MeasureTheory Complex
open scoped ContDiff

namespace WeilParity

/-! ## The Weil distribution, prime side -/

/-- The pole terms `h(i/2) + h(−i/2) = ∫ g(u)(e^{u/2} + e^{−u/2}) du`. -/
def poleTerm (g : ℝ → ℝ) : ℝ := ∫ u, g u * (Real.exp (u / 2) + Real.exp (-u / 2))

/-- The prime terms `Σ_n Λ(n) n^{−1/2} (g(log n) + g(−log n))` (a finite sum for compactly supported `g`). -/
def primeTerm (g : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * (g (Real.log n) + g (-Real.log n))

/-- The digamma function `Γ'/Γ`. -/
def digammaC (z : ℂ) : ℂ := deriv Complex.Gamma z / Complex.Gamma z

/-- The cosine transform `∫ g(u) cos(ru) du = Re h(r)` for real `g`. -/
def cosTransform (g : ℝ → ℝ) (r : ℝ) : ℝ := ∫ u, g u * Real.cos (r * u)

/-- The archimedean weight `Re ψ(1/4 + ir/2)`. -/
def archWeight (r : ℝ) : ℝ := (digammaC (1 / 4 + ((r / 2 : ℝ) : ℂ) * I)).re

/-- The archimedean term `(1/2π) ∫ Re h(r) Re ψ(1/4 + ir/2) dr − g(0) log π`. -/
def archTerm (g : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (∫ r, cosTransform g r * archWeight r) - Real.log Real.pi * g 0

/-- **The Weil distribution** `W(g) = Σ_ρ h(γ_ρ)` (explicit formula), prime side. -/
def weil (g : ℝ → ℝ) : ℝ := poleTerm g - primeTerm g + archTerm g

/-! ## The Weil distribution is even -/

/-! ## Convolution squares and their parity -/

/-! ## The parity partition function `Z = g + z·h` has `h = 0` -/

/-! ## The thesis's Lee–Yang engine, re-proved, on the parity partition function -/

/-! ## What is left: the two sectors -/

end WeilParity

end

end RH
