import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Vendor.P2M.Definitions.Def_Zeta23_Assembly
import Vendor.P2M.Definitions.Def_Zeta23_Assembly_Inputs
import Vendor.P2M.Definitions.Def_Zeta23_Defs
import Vendor.P2M.Definitions.Def_Zeta23_Hypotheses
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_HermitianPosPart
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_PosIndex
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_Sylvester
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_VonNeumann
import Vendor.P2M.Definitions.Def_Zeta23_PrimeSideTemp
import Vendor.P2M.Definitions.Def_Zeta23_TracesBoundsE
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_Assembly_seamA

open Matrix Finset RHLinalg
open scoped ComplexOrder
open Zeta23
open Assembly
variable (Z : ZeroConfig) (P : Params) (T : ℝ)
variable {Z P T}

theorem Zeta23.Assembly.seamA (hT : 0 ≤ T) (hB : BlockInputs Z P T) {θ₀ : ℝ} (hTl : TailInputs Z P T θ₀)
    (ha : 0 < P.a T) (hL : 0 < P.L T) :
    4 * rtrace (P.hat T (Z.Gz P T)) - frobSq (P.hat T (Z.Gz P T)) - 2 * (Z.N T (2 * T) : ℝ)
      - 3 * (NII Z T : ℝ)
      - θ₀ / (P.a T * P.L T) * (4 + 2 * Real.sqrt (frobSq (P.hat T (Z.Gz P T))) + θ₀ / (P.a T * P.L T))
      ≤ Z.N0star T (2 * T) := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_Assembly_seamA.solution

