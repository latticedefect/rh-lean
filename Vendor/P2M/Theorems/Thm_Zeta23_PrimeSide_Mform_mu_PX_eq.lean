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
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_PrimeSide_Mform_mu_PX_eq

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction
open Zeta23
open PrimeSide
variable (cϱ lam : ℝ)

theorem Zeta23.PrimeSide.Mform_mu_PX_eq {p : Setting} {F : LocalFun} (hΦ : Continuous F.Phi) (hμ : Continuous Zeta23.mu) :
    Mform F.Phi p.T Zeta23.mu (Zeta23.PX p.X)
      = ∑ n ∈ primeRange p.X, (-(1 / Real.pi) * acoef n)
          * Mform F.Phi p.T Zeta23.mu (fun t => Real.cos (t * ycoef n)) := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_PrimeSide_Mform_mu_PX_eq.solution

