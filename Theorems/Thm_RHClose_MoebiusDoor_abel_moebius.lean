-- GENERATED from thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of RHClose.MoebiusDoor.abel_moebius: docstring stripped, fully-dotted name, namespace -> open.
-- Do not edit; regenerate.
import Definitions.Def_RHClose_MoebiusDoor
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
open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius
open RHClose.MoebiusDoor

theorem RHClose.MoebiusDoor.abel_moebius (s : ℂ) (hs0 : s ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℂ) * (n : ℂ) ^ (-s) =
      (mertens x : ℂ) * (x : ℂ) ^ (-s) +
        s * ∫ t in Set.Ioc (1 : ℝ) x, (mertens t : ℂ) * (t : ℂ) ^ (-s - 1) := by sorry
