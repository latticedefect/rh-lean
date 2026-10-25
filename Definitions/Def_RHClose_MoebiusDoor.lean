-- GENERATED from thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle: mf, mertens, moebiusIntegral, MertensSqrt; module docstring dropped; project imports -> Definitions.
-- Do not edit; regenerate.
import Definitions.Def_RiemannHypothesis_Xi
import Definitions.Def_RiemannHypothesis_Zeros
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Basic


namespace RHClose.MoebiusDoor

open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

noncomputable section

/-- The Mertens function `M(x) = Σ_{n ≤ x} μ(n)`. -/
def mertens (x : ℝ) : ℤ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, μ n

/-- **Square-root cancellation of the Möbius sums** — the comma residual of
`proof_comma_uniformity.md` §5 in Möbius form: for every `ε > 0`, `|M(x)| ≤ C x^{½+ε}` for `x ≥ 1`. -/
def MertensSqrt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |(mertens x : ℝ)| ≤ C * x ^ (1 / 2 + ε)

/-- The analytic continuation candidate: `F(s) = s ∫₁^∞ M(t) t^{-s-1} dt`. -/
def moebiusIntegral (s : ℂ) : ℂ :=
  s * ∫ t in Set.Ioi (1 : ℝ), (mertens t : ℂ) * (t : ℂ) ^ (-s - 1)

/-- Indicator packaging of `mertens` vanishing below `1`, used to view `moebiusIntegral` as
(a multiple of) a Mellin transform `mellin mf (-s)` and invoke
`mellin_differentiableAt_of_isBigO_rpow`. -/
def mf : ℝ → ℂ := Set.indicator (Set.Ioi (1 : ℝ)) (fun t => (mertens t : ℂ))

end

end RHClose.MoebiusDoor
