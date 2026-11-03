import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Vendor.P2M.Definitions.Def_Zeta23_Defs
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_GzGp_EFrhs_eq_Gp

open scoped ComplexConjugate
open Complex MeasureTheory Set
open Zeta23
variable (P : Params) (T : ℝ)

theorem Zeta23.GzGp.EFrhs_eq_Gp (k l : Fin (P.d T)) :
    (∫ τ : ℝ, paperFT (P.fk T k) τ * conj (paperFT (P.fk T l) τ) *
      (nuX (Real.exp (P.L T)) τ : ℂ)) = P.Gp T k l := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_GzGp_EFrhs_eq_Gp.solution

