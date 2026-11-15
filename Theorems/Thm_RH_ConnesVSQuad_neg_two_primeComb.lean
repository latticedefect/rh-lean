-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean@b64d42b5 (lines 1-39, 50-71, 107-599; commit b64d42b5, plans 2026-11-08/connes quadratic: ArchLevy) :: RH.ConnesVSQuad.neg_two_primeComb
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean; laid out at the pin as module Plans.Nov08.ConnesQuadArchLevy = config preamble + lines 1-39, 50-71, 107-599 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_neg_two_primeComb
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVSQuad

section
open MeasureTheory Filter Topology RH.Thesis

open scoped ArithmeticFunction in
/-- **The prime part as a Dirac pairing**: `−2 Σ_{n≤x} Λ(n)n^{−½} A_g(log n) = Σ_{n≤x} (−Λ(n)n^{−½}) · 2A_g(log n)`,
the pairing of `2A_g` with the prime comb `−Σ Λ(n)n^{−½} δ_{log n}` on `[0, log x]`, the prime kernel whose
Fourier-basis matrix is the hypothesis `RH.ConnesVS.SpecialQ` of `RH.ConnesVS.theorem_6_1`. -/
@[blueprint "thm:rh-connesvsquad-neg-two-primecomb"]
theorem neg_two_primeComb (x : ℝ) (g : ℝ → ℝ) :
    -(2 * primeComb x g)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ n / Real.sqrt (n : ℝ)) * (2 * autocorr g (Real.log (n : ℝ))) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_neg_two_primeComb.solution

end

end RH.ConnesVSQuad
