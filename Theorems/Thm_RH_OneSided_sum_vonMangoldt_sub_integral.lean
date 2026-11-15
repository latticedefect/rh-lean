-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/AbelBridge.lean@ed6b75ee (lines 5-149; commit ed6b75ee, the Abel bridge from prime sums to the pole-compensated error) :: RH.OneSided.sum_vonMangoldt_sub_integral
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/AbelBridge.lean; laid out at the pin as module Plans.Nov15.AbelBridge = config preamble + lines 5-149 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_sum_vonMangoldt_sub_integral
import Definitions.Def_PoleReader
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.TypeTags
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- **The Abel bridge.** For `F` of class `C¹` vanishing outside `[c, d]`, `1 < c ≤ d`:
`Σ_{n ≤ d+1} F(n) Λ(n) − ∫₁^{d+1} F = −∫₁^{d+1} errP(t) F′(t) dt`.
Proof path: turns the primes-minus-pole part of the Weil form's far pairing into a reader of `ψ(t) − t`. -/
@[blueprint "thm:rh-onesided-sum-vonmangoldt-sub-integral"]
theorem sum_vonMangoldt_sub_integral (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {c d : ℝ} (hc : 1 < c) (hcd : c ≤ d)
    (hsupp : ∀ t : ℝ, t ∉ Icc c d → F t = 0) :
    (∑ k ∈ Finset.Icc 1 ⌊d + 1⌋₊, F k * Λ k) - ∫ t in (1 : ℝ)..(d + 1), F t
      = -∫ t in (1 : ℝ)..(d + 1), errP t * deriv F t := by p2m_exact_reverting @P2MW.S_RH_OneSided_sum_vonMangoldt_sub_integral.solution

end

end RH.OneSided
