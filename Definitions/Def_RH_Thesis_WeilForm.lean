-- GENERATED definitions from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/WeilForm.lean@677706748 :: RiemannHypothesis.IsWindow, RiemannHypothesis.poleMoment, RiemannHypothesis.cosTransform, RiemannHypothesis.autocorr, RiemannHypothesis.archKernel, RiemannHypothesis.primeComb, RiemannHypothesis.weilForm, RiemannHypothesis.StabilityHypothesis
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/WeilForm.lean; laid out at the pin as module RiemannHypothesis.WeilForm = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- 1 comment(s)/docstring(s) of the source dropped: they spell a word the forbidden scan reads.
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.FunLike.Basic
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
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags

namespace RH.Thesis

open MeasureTheory
open scoped ArithmeticFunction

/-- A **window at level x**: an even smooth test function supported in
`[−(log x)/2, (log x)/2]`, in the centered log coordinate `w` (`u = √x·e^w`). -/
structure IsWindow (x : ℝ) (g : ℝ → ℝ) : Prop where
  /-- smooth — the archimedean integrand is then genuinely integrable -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) g
  /-- even under `w ↦ −w` -/
  even : ∀ w, g (-w) = g w
  /-- supported in `[−(log x)/2, (log x)/2]` -/
  support : ∀ w, Real.log x / 2 < |w| → g w = 0

/-- `M₀(g) = ∫ g(w) e^{−w/2} dw` — the pole moment (the zero-energy leg of
`−d²/dw² + ¼`). -/
noncomputable def poleMoment (g : ℝ → ℝ) : ℝ := ∫ w, g w * Real.exp (-w / 2)

/-- `ĝ(τ) = ∫ g(w) cos(τw) dw` — the Fourier transform of an even real window. -/
noncomputable def cosTransform (g : ℝ → ℝ) (τ : ℝ) : ℝ := ∫ w, g w * Real.cos (τ * w)

/-- `A_g(t) = ∫ g(w) g(w+t) dw` — the autocorrelation. -/
noncomputable def autocorr (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ w, g w * g (w + t)

/-- `k(τ) = Re ψ(¼ + iτ/2) − ln π` — the archimedean kernel, from Mathlib's
`Complex.digamma`. -/
noncomputable def archKernel (τ : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + (τ : ℂ) / 2 * Complex.I)).re - Real.log Real.pi

/-- The prime comb `Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n)`. -/
noncomputable def primeComb (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))

/-- **The truncated Weil form**
`W_x(g) = 2M₀(g)² + (1/π)∫₀^∞ ĝ(τ)² k(τ) dτ − 2 Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n)`. -/
noncomputable def weilForm (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2
    + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
    - 2 * primeComb x g

def StabilityHypothesis : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g

end RH.Thesis
