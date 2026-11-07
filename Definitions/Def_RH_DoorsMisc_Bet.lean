-- GENERATED definitions from intake/raw/plans_2026-11-01/bet/Bet.lean@52d7e1eb (whole file; commit 52d7e1eb, the frequency split, the UV threshold, S1+S2 => PFAt and the refutation of S2 (Door-2 Fourier copies stay as helpers)) :: RH.Bet.D2.primeSym, RH.Bet.D2.weilKernel, RH.Bet.IR, RH.Bet.UV, RH.Bet.Sx, RH.Bet.mLow, RH.Bet.Tcut, RH.Bet.Kpos, RH.Bet.Kneg, RH.Bet.PFAt, RH.Bet.S3, RH.Bet.Uen, RH.Bet.Len, RH.Bet.kappa, RH.Bet.LeakAt, RH.Bet.bumpF, RH.Bet.B1, RH.Bet.B2, RH.Bet.G0
-- (intake copy intake/raw/plans_2026-11-01/bet/Bet.lean; laid out at the pin as module Plans.Nov01.Bet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.NatCast
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Defs.PartialOrder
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

namespace RH.Bet.D2

section
open MeasureTheory RH.Thesis
open scoped FourierTransform Convolution

open scoped ArithmeticFunction in
/-- `P_x(τ) = Σ_{n ≤ x} Λ(n) n^{-1/2} cos(τ log n)`: the cosine transform of the prime comb. -/
noncomputable def primeSym (x τ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) * Real.cos (τ * Real.log (n : ℝ))

end

end RH.Bet.D2

namespace RH.Bet.D2

section
open MeasureTheory RH.Thesis
open scoped FourierTransform Convolution

/-- The Weil kernel at level `x` on the photon-free sector: `k(τ) − 2 P_x(τ)`. -/
noncomputable def weilKernel (x τ : ℝ) : ℝ := archKernel τ - 2 * primeSym x τ

end

end RH.Bet.D2

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- The infrared part `(1/π) ∫_{(0,T]} ĝ² (k − 2 P_x)`. -/
noncomputable def IR (x T : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * weilKernel x τ

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- The ultraviolet part `(1/π) ∫_{(T,∞)} ĝ² (k − 2 P_x)`. -/
noncomputable def UV (x T : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 * weilKernel x τ

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- `S(x) = Σ_{n ≤ x} Λ(n)/√n`. -/
noncomputable def Sx (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ)

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- The lower bound `m_x(T)` for the Weil kernel on `τ ≥ T`. -/
noncomputable def mLow (x T : ℝ) : ℝ := -5.39 - 2 * Sx x + (1 / 2) * Real.log (T / 2)

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- **The explicit UV threshold**: `T(x) = 2 exp(10.78 + 4 S(x))`, `S(x) = Σ_{n≤x} Λ(n)/√n`. -/
noncomputable def Tcut (x : ℝ) : ℝ := 2 * Real.exp (10.78 + 4 * Sx x)

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- The positive part `(k − 2P_x)₊` of the Weil kernel. -/
noncomputable def Kpos (x τ : ℝ) : ℝ := max (weilKernel x τ) 0

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- The negative part `(2P_x − k)₊` of the Weil kernel (S3's left-hand integrand). -/
noncomputable def Kneg (x τ : ℝ) : ℝ := max (2 * primeSym x τ - archKernel τ) 0

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- Photon-free positivity at the single level `x`. -/
def PFAt (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- **S3 (IR compensation), as stated**: `∫_{(0,T]} ĝ²(2P_x − k)₊ ≤ ∫_{(0,∞)} ĝ²(k − 2P_x)₊`
on photon-free windows of level `x`.  (Right-hand side over the whole ray: the positive part of the integrand,
infrared and ultraviolet together.) -/
def S3 (x T : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * Kneg x τ
      ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Kpos x τ

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- High-frequency energy `U_T(g) = ∫_{(T,∞)} ĝ²`. -/
noncomputable def Uen (T : ℝ) (g : ℝ → ℝ) : ℝ := ∫ τ in Set.Ioi T, cosTransform g τ ^ 2

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- Low-frequency energy `L_T(g) = ∫_{(0,T]} ĝ²`. -/
noncomputable def Len (T : ℝ) (g : ℝ → ℝ) : ℝ := ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- The infrared floor constant `κ(x) = 5.39 + 2 S(x)`. -/
noncomputable def kappa (x : ℝ) : ℝ := 5.39 + 2 * Sx x

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- **S2 (leakage requirement at level `x`, cut `T`)**: every photon-free window of level `x` has
`κ(x)·L_T ≤ m_x(T)·U_T`, i.e. `U_T ≥ (κ/m)·L_T`.  This is the (only) form of the uncertainty principle that the
bet can use. -/
def LeakAt (x T : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → kappa x * Len T g ≤ mLow x T * Uen T g

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

noncomputable def bumpF : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- An even smooth bump, supported in `|w| < 2`, equal to `2` at `0`. -/
noncomputable def B1 (w : ℝ) : ℝ := bumpF w + bumpF (-w)

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- The same bump dilated by 2: supported in `|w| < 4`. -/
noncomputable def B2 (w : ℝ) : ℝ := B1 (w / 2)

end

end RH.Bet

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- The photon-free combination `G = M(B2)·B1 − M(B1)·B2`. -/
noncomputable def G0 (w : ℝ) : ℝ := poleMoment B2 * B1 w - poleMoment B1 * B2 w

end

end RH.Bet
