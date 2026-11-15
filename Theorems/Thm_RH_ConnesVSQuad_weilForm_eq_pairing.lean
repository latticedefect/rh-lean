-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean@b64d42b5 (lines 1-39, 50-71, 107-599; commit b64d42b5, plans 2026-11-08/connes quadratic: ArchLevy) :: RH.ConnesVSQuad.weilForm_eq_pairing
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean; laid out at the pin as module Plans.Nov08.ConnesQuadArchLevy = config preamble + lines 1-39, 50-71, 107-599 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_weilForm_eq_pairing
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
/-- **The truncated Weil form as one pairing on `[0, log x]`**: for a window at level `x > 1`, with `φ = 2A_g`,
`W_x(g) = ∫₀ᴸ 2cosh(y/2) φ(y) dy + archPair L φ + Σ_{n≤x} (−Λ(n)n^{−½}) φ(log n)`, `L = log x`: pole density, the
archimedean distribution and the prime comb, the three kernels whose summed Fourier-basis matrix is the hypothesis
`SpecialQ` of `RH.ConnesVS.theorem_6_1`. -/
@[blueprint "thm:rh-connesvsquad-weilform-eq-pairing"]
theorem weilForm_eq_pairing {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g = (∫ y in (0:ℝ)..Real.log x, 2 * Real.cosh (y / 2) * (2 * autocorr g y))
      + archPair (Real.log x) (fun y => 2 * autocorr g y)
      + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ n / Real.sqrt (n : ℝ)) * (2 * autocorr g (Real.log (n : ℝ))) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_weilForm_eq_pairing.solution

end

end RH.ConnesVSQuad
