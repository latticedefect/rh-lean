-- GENERATED definitions from intake/raw/plans_2026-11-08/null_window/NullWindow.lean@a054f688 (lines 1-2651, 2663-2688; commit a054f688, the null-window route: the widening step at n from the absence of a critical null vector) :: RH.Connections.NullWindow.weilB, RH.Connections.NullWindow.PosAt, RH.Connections.NullWindow.IsNullVector
-- (intake copy intake/raw/plans_2026-11-08/null_window/NullWindow.lean; laid out at the pin as module Plans.Nov08.NullWindow = config preamble + lines 1-2651, 2663-2688 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit53 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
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
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Connections.NullWindow

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction

/-- The polarised Weil form: `B_x(g, h) = 2 M₀(g) M₀(h) + (1/π) ∫₀^∞ ĝ ĥ k − Σ_{n ≤ x} Λ(n) n^{-1/2} (C_{g,h} + C_{h,g})(log n)`, with
`C_{g,h}(u) = ∫ g(w) h(w + u) dw` (`RH.ConnectWeil.crossAutocorr`). -/
noncomputable def weilB (x : ℝ) (g h : ℝ → ℝ) : ℝ :=
  2 * poleMoment g * poleMoment h
    + (1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform g τ * cosTransform h τ * archKernel τ)
    - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) *
        (RH.ConnectWeil.crossAutocorr g h (Real.log (n : ℝ)) + RH.ConnectWeil.crossAutocorr h g (Real.log (n : ℝ)))

end

end RH.Connections.NullWindow

namespace RH.Connections.NullWindow

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction
variable {y : ℝ} {g h : ℝ → ℝ}

/-- Positivity of the fixed form `W_n` on photon-free windows of level `y`. -/
def PosAt (n y : ℝ) : Prop := ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 → 0 ≤ weilForm n g

end

end RH.Connections.NullWindow

namespace RH.Connections.NullWindow

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction
variable {y : ℝ} {g h : ℝ → ℝ}
open Filter Topology

/-- **A null vector at level `y`** for the fixed form `W_x`: an even `g* ∈ L²` vanishing outside `[−log y/2, log y/2]`,
with `∫ g*² = 1`, `M₀(g*) = 0`, `ĝ*² k` integrable on `(0, ∞)`, `W_x(g*) = 0`, and, for every photon-free window `h` of
level `y`, `ĝ* ĥ k` integrable on `(0, ∞)` and `B_x(g*, h) = 0` (the weak Euler–Lagrange equation). -/
def IsNullVector (x y : ℝ) (gs : ℝ → ℝ) : Prop :=
  MemLp gs 2 volume ∧ (∀ w, gs (-w) = gs w) ∧ (∀ w, Real.log y / 2 < |w| → gs w = 0) ∧
    ∫ w, gs w ^ 2 = 1 ∧ poleMoment gs = 0 ∧
    IntegrableOn (fun τ => cosTransform gs τ ^ 2 * archKernel τ) (Ioi 0) ∧ weilForm x gs = 0 ∧
    ∀ h : ℝ → ℝ, IsWindow y h → poleMoment h = 0 →
      IntegrableOn (fun τ => cosTransform gs τ * cosTransform h τ * archKernel τ) (Ioi 0) ∧ weilB x gs h = 0

end

end RH.Connections.NullWindow
