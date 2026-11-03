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
import Vendor.P2M.Definitions.Def_Zeta23_PrimeSideA_Basic
import Vendor.P2M.Definitions.Def_Zeta23_PrimeSideA_Defs
import Vendor.P2M.Definitions.Def_Zeta23_PrimeSideB_Concrete
import Vendor.P2M.Definitions.Def_Zeta23_PrimeSideTemp
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_PrimeSide_evBound_of_eventuallyAt

open Real Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction
open Zeta23
open PrimeSide
variable (P : Params) (T : ℝ)
variable {P}

theorem Zeta23.PrimeSide.evBound_of_eventuallyAt {cϱ : ℝ} (hLoc : LocalHypsEventually cϱ P)
    {f g : Setting → LocalFun → ℝ}
    (h : ∃ C : ℝ, EventuallyAt cϱ P.lam (fun p F => |f p F| ≤ C * g p F))
    (hg : ∀ᶠ T in atTop, 0 ≤ g (P.toSetting T) (P.localFun T)) :
    EvBound (fun T => f (P.toSetting T) (P.localFun T))
      (fun T => g (P.toSetting T) (P.localFun T)) := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_PrimeSide_evBound_of_eventuallyAt.solution

