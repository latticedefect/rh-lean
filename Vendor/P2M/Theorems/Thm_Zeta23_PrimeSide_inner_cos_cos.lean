import Mathlib
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Vendor.P2M.Definitions.Def_Zeta23_Defs
import Vendor.P2M.Definitions.Def_Zeta23_Hypotheses
import Vendor.P2M.Definitions.Def_Zeta23_PrimeSideA_Defs
import Vendor.P2M.Definitions.Def_Zeta23_PrimeSideB_PPKernel
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_PrimeSide_inner_cos_cos

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction ComplexConjugate
open Zeta23
open PrimeSide
variable {T : ℝ}

theorem Zeta23.PrimeSide.inner_cos_cos (hT : 0 ≤ T) {x : ℝ} (hx : |x| ≤ T) (y y' : ℝ) :
    ∫ τ' in Ix T x, Real.cos ((x + τ') * y) * Real.cos (τ' * y')
      = (Jker (y - y') (x * y) (max (T - x) T) (min (2 * T - x) (2 * T))
          + Jker (y + y') (x * y) (max (T - x) T) (min (2 * T - x) (2 * T))) / 2 := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_PrimeSide_inner_cos_cos.solution

