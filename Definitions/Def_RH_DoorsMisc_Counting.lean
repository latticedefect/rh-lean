-- GENERATED definitions from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.A.thermal, RH.Counting.B.phase, RH.Counting.B.theta, RH.Counting.B.modExp, RH.Counting.Door2Verbatim.primeSym, RH.Counting.Door2Verbatim.weilKernel, RH.Counting.B.floorTerm, RH.Counting.B.flipTerm, RH.Counting.C.Zr, RH.Counting.C.gammaAmp, RH.Counting.C.hardyZ, RH.Counting.D.zerosUpTo, RH.Counting.D.onLineUpTo, RH.Counting.D.N, RH.Counting.D.N₀
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.RiemannZeta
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

namespace RH.Counting.A

section
open Complex

/-- A thermal two-point function of a primary of weight `h` at the modular temperature, in the scaling variable
`x = π t / β`: `G_h(x) = (cosh x)^(-2h)`. (Real argument; `cosh x ≥ 1` so the real power is the honest one.) -/
noncomputable def thermal (h x : ℝ) : ℝ := (Real.cosh x) ^ (-2 * h)

end

end RH.Counting.A

namespace RH.Counting.B

section
open Complex
open RH.Thesis

/-- The continuous phase `Φ(t) = ∫₀ᵗ ½ Re ψ(¼ + is/2) ds` (= `Im log Γ(¼ + it/2)` along the continuous branch). -/
noncomputable def phase (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (1 / 2) * (Complex.digamma (1 / 4 + (s : ℂ) / 2 * I)).re

end

end RH.Counting.B

namespace RH.Counting.B

section
open Complex
open RH.Thesis

/-- `θ(t) = Φ(t) - (t/2) log π`, the Riemann-Siegel theta function (continuous branch). -/
noncomputable def theta (t : ℝ) : ℝ := phase t - t / 2 * Real.log Real.pi

end

end RH.Counting.B

namespace RH.Counting.B

section
open Complex
open RH.Thesis

/-- The (continuous) modulus exponent `C(t) = ∫₀ᵗ ½ Im ψ(¼ + is/2) ds`. -/
noncomputable def modExp (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (1 / 2) * (Complex.digamma (1 / 4 + (s : ℂ) / 2 * I)).im

end

end RH.Counting.B

namespace RH.Counting.Door2Verbatim

section
open Complex
open MeasureTheory RH.Thesis
open scoped FourierTransform Convolution

open scoped ArithmeticFunction in
/-- `P_x(τ) = Σ_{n ≤ x} Λ(n) n^{-1/2} cos(τ log n)`: the cosine transform of the prime comb. -/
noncomputable def primeSym (x τ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) * Real.cos (τ * Real.log (n : ℝ))

end

end RH.Counting.Door2Verbatim

namespace RH.Counting.Door2Verbatim

section
open Complex
open MeasureTheory RH.Thesis
open scoped FourierTransform Convolution

/-- The Weil kernel at level `x` on the photon-free sector: `k(τ) − 2 P_x(τ)`. -/
noncomputable def weilKernel (x τ : ℝ) : ℝ := archKernel τ - 2 * primeSym x τ

end

end RH.Counting.Door2Verbatim

namespace RH.Counting.B

section
open Complex
open MeasureTheory RH.Thesis RH.Counting.Door2Verbatim

/-- The thermal floor of the window `g`: `(2/π) ∫₀^∞ ĝ² θ'` (smooth zero density against the window's spectrum). -/
noncomputable def floorTerm (g : ℝ → ℝ) : ℝ :=
  (2 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * deriv theta τ

end

end RH.Counting.B

namespace RH.Counting.B

section
open Complex
open MeasureTheory RH.Thesis RH.Counting.Door2Verbatim

/-- The prime half-flip term of the window `g` at level `x`: `(2/π) ∫₀^∞ ĝ² P_x`. -/
noncomputable def flipTerm (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (2 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * primeSym x τ

end

end RH.Counting.B

namespace RH.Counting.C

section
open Complex

/-- **The flip function.**  `Zr(t) = Re Λ(½ + it)`: real, even. -/
noncomputable def Zr (t : ℝ) : ℝ := (completedRiemannZeta (1 / 2 + (t : ℂ) * I)).re

end

end RH.Counting.C

namespace RH.Counting.C

section
open Complex
open RH.Counting.B

/-- `A(t) = π^{-1/4} |Γ(¼ + it/2)| > 0`. -/
noncomputable def gammaAmp (t : ℝ) : ℝ := Real.pi ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I)‖

end

end RH.Counting.C

namespace RH.Counting.C

section
open Complex
open RH.Counting.B

/-- **Hardy's Z function** `Z(t) = Re (e^{iθ(t)} ζ(½ + it))`. -/
noncomputable def hardyZ (t : ℝ) : ℝ := (Complex.exp ((theta t : ℂ) * I) * riemannZeta (1 / 2 + (t : ℂ) * I)).re

end

end RH.Counting.C

namespace RH.Counting.D

section
open Complex
open RH.Thesis

/-- Nontrivial zeros with `0 < Im ρ ≤ T`. -/
def zerosUpTo (T : ℝ) : Set ℂ := {ρ | IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T}

end

end RH.Counting.D

namespace RH.Counting.D

section
open Complex
open RH.Thesis

/-- The ones on the critical line. -/
def onLineUpTo (T : ℝ) : Set ℂ := {ρ | ρ ∈ zerosUpTo T ∧ ρ.re = 1 / 2}

end

end RH.Counting.D

namespace RH.Counting.D

section
open Complex
open RH.Thesis

/-- `N(T)`: the number of (distinct) nontrivial zeros with `0 < Im ρ ≤ T`. -/
noncomputable def N (T : ℝ) : ℕ := (zerosUpTo T).ncard

end

end RH.Counting.D

namespace RH.Counting.D

section
open Complex
open RH.Thesis

/-- `N₀(T)`: the number of those on the critical line ("aligned"). -/
noncomputable def N₀ (T : ℝ) : ℕ := (onLineUpTo T).ncard

end

end RH.Counting.D
