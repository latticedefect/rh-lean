-- GENERATED definitions from intake/raw/plans_2026-11-01/connect_weil/ConnectWeil.lean@864e3fa (whole file; namespace RH.ConnectWeil; imports the sealed unit-20/22 vendored modules PhotonSplit, EvenGround, WidenCore as they are) :: RH.ConnectWeil.crossAutocorr, RH.ConnectWeil.primeBilin, RH.ConnectWeil.archBilin, RH.ConnectWeil.weilBilin, RH.ConnectWeil.combo, RH.ConnectWeil.ArchInt, RH.ConnectWeil.gram, RH.ConnectWeil.poleVec, RH.ConnectWeil.PFSpan, RH.ConnectWeil.PosSpan, RH.ConnectWeil.PFMat, RH.ConnectWeil.ArchWin, RH.ConnectWeil.WidenCore
-- (intake copy intake/raw/plans_2026-11-01/connect_weil/ConnectWeil.lean; laid out at the pin as module Plans.Nov01.ConnectWeil = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Notation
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
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis

/-- Cross-autocorrelation `A_{g,h}(t) = ∫ g(w) h(w+t) dw`; `crossAutocorr g g = autocorr g`. -/
noncomputable def crossAutocorr (g h : ℝ → ℝ) (t : ℝ) : ℝ := ∫ w, g w * h (w + t)

end

end RH.ConnectWeil

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis

/-- The bilinear prime comb `Σ_{n≤x} Λ(n) n^{-1/2} A_{g,h}(log n)`. -/
noncomputable def primeBilin (x : ℝ) (g h : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * crossAutocorr g h (Real.log (n : ℝ))

end

end RH.ConnectWeil

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis

/-- The bilinear archimedean integral `∫₀^∞ ĝ(τ) ĥ(τ) k(τ) dτ`. -/
noncomputable def archBilin (g h : ℝ → ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ * cosTransform h τ * archKernel τ

end

end RH.ConnectWeil

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis

/-- The bilinear Weil form: pole term `2 M₀(g) M₀(h)`, arch term `(1/π) ∫ ĝ ĥ k`, prime term with the cross-autocorrelation. -/
noncomputable def weilBilin (x : ℝ) (g h : ℝ → ℝ) : ℝ :=
  2 * poleMoment g * poleMoment h + (1 / Real.pi) * archBilin g h - 2 * primeBilin x g h

end

end RH.ConnectWeil

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis
variable {ι : Type*} [Fintype ι]

/-- The linear combination `Σ vᵢ φᵢ`. -/
def combo (φ : ι → ℝ → ℝ) (v : ι → ℝ) : ℝ → ℝ := fun w => ∑ i, v i * φ i w

end

end RH.ConnectWeil

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis
variable {ι : Type*} [Fintype ι]
variable {y : ℝ} {φ : ι → ℝ → ℝ}

/-- The arch integrand `ĝᵢ ĝⱼ k` is integrable on `(0,∞)` for all pairs of the family. -/
def ArchInt (φ : ι → ℝ → ℝ) : Prop :=
  ∀ i j, IntegrableOn (fun τ => cosTransform (φ i) τ * cosTransform (φ j) τ * archKernel τ) (Set.Ioi 0)

end

end RH.ConnectWeil

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis
variable {ι : Type*} [Fintype ι]
variable {y : ℝ} {φ : ι → ℝ → ℝ}

/-- The Gram matrix of the arch-plus-prime part `A₀`: `A₀ᵢⱼ = (1/π) ∫ ĝᵢĝⱼk − 2 Σ_{n≤x} Λ(n)n^{-1/2} A_{φᵢ,φⱼ}(log n)`. -/
noncomputable def gram (x : ℝ) (φ : ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  fun i j => (1 / Real.pi) * archBilin (φ i) (φ j) - 2 * primeBilin x (φ i) (φ j)

end

end RH.ConnectWeil

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis
variable {ι : Type*} [Fintype ι]
variable {y : ℝ} {φ : ι → ℝ → ℝ}

/-- The pole vector `cᵢ = M₀(φᵢ)`. -/
noncomputable def poleVec (φ : ι → ℝ → ℝ) : ι → ℝ := fun i => poleMoment (φ i)

end

end RH.ConnectWeil

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis
variable {ι : Type*} [Fintype ι] {y : ℝ} {φ : ι → ℝ → ℝ}

/-- Photon-free positivity of `weilForm x` on the span of `φ` (the finite-span form of `PFLevel`). -/
def PFSpan (x : ℝ) (φ : ι → ℝ → ℝ) : Prop :=
  ∀ v : ι → ℝ, poleMoment (combo φ v) = 0 → 0 ≤ weilForm x (combo φ v)

end

end RH.ConnectWeil

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis
variable {ι : Type*} [Fintype ι] {y : ℝ} {φ : ι → ℝ → ℝ}

/-- Full positivity of `weilForm x` on the span of `φ`. -/
def PosSpan (x : ℝ) (φ : ι → ℝ → ℝ) : Prop := ∀ v : ι → ℝ, 0 ≤ weilForm x (combo φ v)

end

end RH.ConnectWeil

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis
variable {ι : Type*} [Fintype ι] {y : ℝ} {φ : ι → ℝ → ℝ}

/-- The matrix condition: `A₀` is non-negative on `c^⊥`. -/
def PFMat (x : ℝ) (φ : ι → ℝ → ℝ) : Prop :=
  ∀ w : ι → ℝ, poleVec φ ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (gram x φ *ᵥ w)

end

end RH.ConnectWeil

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis

/-- The arch integrand `ĝ² k` is integrable on `(0,∞)` for every level-`y` window (discharged in `ArchInt.lean`). -/
def ArchWin (y : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow y g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0)

end

end RH.ConnectWeil

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis

/-- Photon-free positivity of the Weil form at level `n`, on windows of level `n+1` (the sealed `widen_core` at `n`). -/
def WidenCore (n : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g

end

end RH.ConnectWeil
