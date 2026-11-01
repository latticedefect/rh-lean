-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.MoebiusDoor.abel_moebius
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean; laid out at the pin as module Plans.Nov01.MoebiusDoor = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_MoebiusDoor_abel_moebius
import Definitions.Def_RH_Thesis_MoebiusDoor
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.MoebiusDoor

noncomputable section
open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

/-- **Abel summation for the Möbius sums**: for `x ≥ 1` and `s ≠ 0`,
`Σ_{n ≤ x} μ(n) n^{-s} = M(x) x^{-s} + s ∫₁ˣ M(t) t^{-s-1} dt`, via `sum_mul_eq_sub_integral_mul₀`
with `c = μ`, `f t = t^{-s}`, `f' t = -s t^{-s-1}` (Abel summation's natural shape: sum over
`Icc 0 ⌊x⌋₊` — equal to `Icc 1 ⌊x⌋₊` since `μ 0 = 0` — and integral over `Ioc 1 x` rather than
`Icc 1 x`, a measure-zero difference; `hs0 : s ≠ 0` added since `sum_mul_eq_sub_integral_mul₀`'s
underlying derivative lemma `Complex.deriv_ofReal_cpow_const` needs the exponent nonzero, and every
downstream use has `Re s > 1/2 > 0`). -/
@[blueprint "thm:thesis-moebiusdoor-abel-moebius"]
theorem abel_moebius (s : ℂ) (hs0 : s ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℂ) * (n : ℂ) ^ (-s) =
      (mertens x : ℂ) * (x : ℂ) ^ (-s) +
        s * ∫ t in Set.Ioc (1 : ℝ) x, (mertens t : ℂ) * (t : ℂ) ^ (-s - 1) := by p2m_exact_reverting @P2MW.S_RH_Thesis_MoebiusDoor_abel_moebius.solution

end

end RH.Thesis.MoebiusDoor
