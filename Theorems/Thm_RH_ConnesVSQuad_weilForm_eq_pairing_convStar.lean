-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean@b64d42b5 (lines 1-39, 50-71, 107-599; commit b64d42b5, plans 2026-11-08/connes quadratic: ArchLevy) :: RH.ConnesVSQuad.weilForm_eq_pairing_convStar
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean; laid out at the pin as module Plans.Nov08.ConnesQuadArchLevy = config preamble + lines 1-39, 50-71, 107-599 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_weilForm_eq_pairing_convStar
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVSQuad

section
open MeasureTheory Filter Topology RH.Thesis RH.Thesis.LevyEnergy

open scoped ArithmeticFunction in
/-- **The truncated Weil form as the paper's form** `(7)` at `f = g = G`, `G = g`: with
`φ(y) = Re((G* ∗ G)(y) + (G* ∗ G)(−y))`, `W_x(g) = ∫₀ᴸ 2cosh(y/2) φ(y) dy + archPair L φ + Σ_{n≤x} (−Λ(n)n^{−½}) φ(log n)`;
the same three functionals on `y ↦ (U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)` give the matrix of the Weil kernel. -/
@[blueprint "thm:rh-connesvsquad-weilform-eq-pairing-convstar"]
theorem weilForm_eq_pairing_convStar {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g =
      (∫ y in (0:ℝ)..Real.log x, 2 * Real.cosh (y / 2) *
          (convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) y
            + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-y)).re)
      + archPair (Real.log x) (fun y => (convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) y
            + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-y)).re)
      + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ n / Real.sqrt (n : ℝ)) *
          (convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (Real.log (n : ℝ))
            + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-Real.log (n : ℝ))).re := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_weilForm_eq_pairing_convStar.solution

end

end RH.ConnesVSQuad
