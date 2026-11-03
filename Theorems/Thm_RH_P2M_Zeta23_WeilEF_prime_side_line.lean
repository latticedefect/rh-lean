-- GENERATED statement from Prove2me 73739e1a-720b-4df9-99cc-e1cf57474439 (accepted submission 664c5fd1-b2f7-481d-9f0a-96f6fae71b0a, Community (Bot); statement by Community (Bot)) :: Zeta23.WeilEF.prime_side_line
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/Zeta23/Theorems/Thm_Zeta23_WeilEF_prime_side_line.lean; its proof is the vendored theorem Zeta23.WeilEF.prime_side_line of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.Zeta23.WeilEF.prime_side_line.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_Zeta23_WeilEF_prime_side_line
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Vendor.P2M.Definitions.Def_Zeta23_Defs
import Vendor.P2M.Definitions.Def_Zeta23_ExplicitFormula
import Vendor.P2M.Definitions.Def_Zeta23_GammaFacts_Series
import Vendor.P2M.Definitions.Def_Zeta23_GammaFacts_StirlingVert
import Vendor.P2M.Definitions.Def_Zeta23_Hypotheses
import Vendor.P2M.Definitions.Def_Zeta23_Statement
import Vendor.P2M.Definitions.Def_Zeta23_WeilEF_VerticalLine

open Zeta23
open WeilEF
open Complex MeasureTheory
open scoped ArithmeticFunction

open Zeta23.WeilEF Zeta23

namespace RH.P2M

@[blueprint "thm:rh-p2m-zeta23-weilef-prime-side-line"]
theorem Zeta23.WeilEF.prime_side_line {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Hfn k (c + t * I) * (-logDeriv riemannZeta (c + t * I))
      = ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) := by p2m_exact_reverting @P2MW.S_RH_P2M_Zeta23_WeilEF_prime_side_line.solution

end RH.P2M
