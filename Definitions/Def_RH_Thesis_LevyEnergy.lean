-- GENERATED definitions from intake/raw/plans_2026-11-02/digamma_fix/LevyEnergy.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Thesis.LevyEnergy.levyTerm, RH.Thesis.LevyEnergy.levyEnergy, RH.Thesis.LevyEnergy.combEnergy, RH.Thesis.LevyEnergy.combMass
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/LevyEnergy.lean; laid out at the pin as module Plans.Nov02.LevyEnergy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.LevyEnergy

section
open MeasureTheory Filter Topology RH.Thesis
open scoped FourierTransform ArithmeticFunction

/-- The `n`-th Lévy term of a window: `∫₀^∞ 2e^{−(2n+½)u}(‖g‖² − A_g(u)) du`. -/
noncomputable def levyTerm (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u)

end

end RH.Thesis.LevyEnergy

namespace RH.Thesis.LevyEnergy

section
open MeasureTheory Filter Topology RH.Thesis
open scoped FourierTransform ArithmeticFunction

/-- **The archimedean jump energy** `E(g) = Σ_n levyTerm g n`. -/
noncomputable def levyEnergy (g : ℝ → ℝ) : ℝ := ∑' n : ℕ, levyTerm g n

end

end RH.Thesis.LevyEnergy

namespace RH.Thesis.LevyEnergy

section
open MeasureTheory Filter Topology RH.Thesis
open scoped FourierTransform ArithmeticFunction

/-- The prime jump energy `C_x(g) = Σ_{n≤x} 2Λ(n)n^{−½}(‖g‖² − A_g(log n))`. -/
noncomputable def combEnergy (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 2 * (Λ n / Real.sqrt (n : ℝ)) * ((∫ w, g w ^ 2) - autocorr g (Real.log (n : ℝ)))

end

end RH.Thesis.LevyEnergy

namespace RH.Thesis.LevyEnergy

section
open MeasureTheory Filter Topology RH.Thesis
open scoped FourierTransform ArithmeticFunction

/-- The comb mass `S_x = Σ_{n≤x} Λ(n) n^{−½}`. -/
noncomputable def combMass (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ)

end

end RH.Thesis.LevyEnergy
