-- GENERATED definitions from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.sections, RH.Sections.wt, RH.Sections.normSq, RH.Sections.FiniteNorm, RH.Sections.dualK, RH.Sections.mass, RH.Sections.Approx, RH.Sections.Tame
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_BerryKeating_Theta
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Max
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
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- The sections: the real span of the dilates `u ↦ e^{x/2} P(e^x u)` of the regularised periodized ground state
`P(u) = Σ_{n ≥ 1} ξ(n u) − 2^{1/4}/(2u)`. -/
def sections : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun x : ℝ => dilate x periodizedReg)

end

end RH.Sections

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- The weight of the strip `(a, b)`: `u^{2a−1}` on `(0, 1]` and `u^{2b−1}` on `(1, ∞)`. -/
def wt (a b u : ℝ) : ℝ := if u ≤ 1 then u ^ (2 * a - 1) else u ^ (2 * b - 1)

end

end RH.Sections

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- The weighted square norm `∫₀^∞ f(u)² w(u) du` of the strip `(a, b)`. -/
def normSq (a b : ℝ) (f : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), f u ^ 2 * wt a b u

end

end RH.Sections

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- `f` is measurable and its weighted square is integrable on `(0, ∞)`. -/
def FiniteNorm (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) ∧
    IntegrableOn (fun u => f u ^ 2 * wt a b u) (Ioi (0 : ℝ))

end

end RH.Sections

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- The dual kernel `u^{2σ−2}/w(u)`: the weighted square of `u^{σ−1}/w(u)`. -/
def dualK (a b σ u : ℝ) : ℝ := u ^ (2 * σ - 2) / wt a b u

end

end RH.Sections

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- The mass of the dual kernel, `1/(2(σ−a)) + 1/(2(b−σ))`. -/
def mass (a b σ : ℝ) : ℝ := 1 / (2 * (σ - a)) + 1 / (2 * (b - σ))

end

end RH.Sections

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta
variable {a b σ : ℝ}

/-- The sections approximate `f` in the norm of the strip `(a, b)`. -/
def Approx (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S ∈ sections,
    FiniteNorm a b (fun u => S u - f u) ∧ normSq a b (fun u => S u - f u) < ε

end

end RH.Sections

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta
variable {a b σ : ℝ}

/-- Continuous on `(0, ∞)`, bounded near `0`, and `O(1/u)` at infinity. -/
def Tame (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioi (0 : ℝ)) ∧ f =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) ∧ f =O[atTop] (fun u : ℝ => u⁻¹)

end

end RH.Sections
