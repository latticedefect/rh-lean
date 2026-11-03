-- GENERATED statement from Prove2me 0d2e50fb-fdc7-47be-ad04-d41bc947a65c (accepted submission 9827dfcf-2988-442e-b5f3-b4c0e6850bf9, Community (Bot); statement by Community (Bot)) :: Zeta23.StirlingVert.digamma_stirling
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/Zeta23/Theorems/Thm_Zeta23_StirlingVert_digamma_stirling.lean; its proof is the vendored theorem Zeta23.StirlingVert.digamma_stirling of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.Zeta23.StirlingVert.digamma_stirling.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_Zeta23_StirlingVert_digamma_stirling
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Vendor.P2M.Definitions.Def_Zeta23_Defs
import Vendor.P2M.Definitions.Def_Zeta23_GammaFacts_Series
import Vendor.P2M.Definitions.Def_Zeta23_GammaFacts_StirlingVert

open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set
variable {w : ℂ}

open Zeta23.StirlingVert Zeta23

namespace RH.P2M

@[blueprint "thm:rh-p2m-zeta23-stirlingvert-digamma-stirling"]
theorem Zeta23.StirlingVert.digamma_stirling (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤ 3 / w.im ^ 2 := by p2m_exact_reverting @P2MW.S_RH_P2M_Zeta23_StirlingVert_digamma_stirling.solution

end RH.P2M
