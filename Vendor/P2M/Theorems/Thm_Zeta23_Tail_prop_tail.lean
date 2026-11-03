import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Matrix
import Vendor.P2M.Definitions.Def_Zeta23_Assembly_Inputs
import Vendor.P2M.Definitions.Def_Zeta23_Defs
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_HermitianPosPart
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_PosIndex
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_Sylvester
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_VonNeumann
import Vendor.P2M.Definitions.Def_Zeta23_Tail
import Vendor.P2M.Definitions.Def_Zeta23_Tail_Basic
import Vendor.P2M.Definitions.Def_Zeta23_Tail_RankOne
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_Tail_prop_tail

open Matrix Finset Complex
open scoped ComplexOrder
open Zeta23
open Tail
open RHLinalg
variable {Z : ZeroConfig} {P : Params} {T A₀ C₁ : ℝ}

theorem Zeta23.Tail.prop_tail {Z : ZeroConfig} {P : Params} {T A₀ C₁ : ℝ} (H : TailHyp Z P T A₀ C₁)
    (ha : 0 < P.a T)
    (hEt : (P.tilde T (Z.Ez P T)).IsHermitian) (hEh : (P.hat T (Z.Ez P T)).IsHermitian) :
    (∀ i, |hEt.eigenvalues i| ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T) ∧
    traceNorm hEt ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T ∧
    traceNorm hEh ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T / (P.a T * P.L T) := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_Tail_prop_tail.solution

