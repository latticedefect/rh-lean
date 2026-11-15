-- GENERATED definitions from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.IsBump, RH.LevinsonStep.shift, RH.LevinsonStep.poleP, RH.LevinsonStep.combS, RH.LevinsonStep.weilS, RH.LevinsonStep.cut, RH.LevinsonStep.weilSB, RH.LevinsonStep.StatPos, RH.LevinsonStep.Cross, RH.LevinsonStep.OddPos
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U63_OddPrimeTwo
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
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
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Uniformizable
import Theorems.Thm_RH_Bet_integrableOn_sq_arch

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory RH.OddPrimeTwo
open scoped ArithmeticFunction

/-- A smooth function supported in `[a, b]` (not required to be even). -/
structure IsBump (a b : ℝ) (u : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) u
  support : ∀ w, w < a ∨ b < w → u w = 0

end

end RH.LevinsonStep

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory RH.OddPrimeTwo
open scoped ArithmeticFunction

/-- Translation by `t`: `(shift t u)(w) = u(w − t)`. -/
def shift (t : ℝ) (u : ℝ → ℝ) : ℝ → ℝ := fun w => u (w - t)

end

end RH.LevinsonStep

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory RH.OddPrimeTwo
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- `∫ u(w) e^{w/2} dw`: the second pole moment (`poleMoment` is `∫ u(w) e^{−w/2} dw`). -/
noncomputable def poleP (u : ℝ → ℝ) : ℝ := ∫ w, u w * Real.exp (w / 2)

end

end RH.LevinsonStep

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory RH.OddPrimeTwo
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- The full prime comb `Σ_n Λ(n) n^{−1/2} A_u(log n)`. -/
noncomputable def combS (u : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) * autocorr u (Real.log (n : ℝ))

end

end RH.LevinsonStep

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory RH.OddPrimeTwo
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- **The stationary Weil form** on a real function `u`:
`2 M₊(u) M₋(u) + (1/π) ∫₀^∞ (C_u² + S_u²) k − 2 Σ_n Λ(n) n^{−1/2} A_u(log n)`, `M_± = ∫ u e^{±w/2}`, `C_u`, `S_u` the cosine and
sine transforms. -/
noncomputable def weilS (u : ℝ → ℝ) : ℝ :=
  2 * (poleP u * poleMoment u)
    + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), (cosTransform u τ ^ 2 + sinTransform u τ ^ 2) * archKernel τ)
    - 2 * combS u

end

end RH.LevinsonStep

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory RH.OddPrimeTwo
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- A smooth cutoff: `1` for `w ≤ c₁`, `0` for `w ≥ c₂`. -/
noncomputable def cut (c₁ c₂ w : ℝ) : ℝ := Real.smoothTransition ((c₂ - w) / (c₂ - c₁))

end

end RH.LevinsonStep

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory RH.OddPrimeTwo
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- The polar pairing of the stationary Weil form, `(W(u + v) − W(u) − W(v)) / 2`. -/
noncomputable def weilSB (u v : ℝ → ℝ) : ℝ := (weilS (fun w => u w + v w) - weilS u - weilS v) / 2

end

end RH.LevinsonStep

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory RH.OddPrimeTwo
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- **Stationary positivity at length `L`**: the stationary Weil form is nonnegative on every smooth function supported in
`[0, L]` (by translation invariance, in any interval of length `L`). -/
def StatPos (L : ℝ) : Prop := ∀ u : ℝ → ℝ, IsBump 0 L u → 0 ≤ weilS u

end

end RH.LevinsonStep

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory RH.OddPrimeTwo
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- **Levinson's condition for the step `L → L'`**: Cauchy–Schwarz between the left copy `[0, L]` and the right copy
`[L' − L, L']` of the length-`L` interval inside `[0, L']`. -/
def Cross (L L' : ℝ) : Prop :=
  ∀ u v : ℝ → ℝ, IsBump 0 L u → IsBump (L' - L) L' v → weilSB u v ^ 2 ≤ weilS u * weilS v

end

end RH.LevinsonStep

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory RH.OddPrimeTwo
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- **Odd-sector positivity at level `x`**: the stationary form (pole term included) is nonnegative on every odd window. -/
def OddPos (x : ℝ) : Prop := ∀ g : ℝ → ℝ, IsOddWindow x g → 0 ≤ weilS g

end

end RH.LevinsonStep
