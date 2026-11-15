-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/AbelBridge.lean@ed6b75ee (lines 5-149; commit ed6b75ee, the Abel bridge from prime sums to the pole-compensated error) :: RH.OneSided.sum_vonMangoldt_sub_integral_of_hasDerivAt
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/AbelBridge.lean; laid out at the pin as module Plans.Nov15.AbelBridge = config preamble + lines 5-149 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_sum_vonMangoldt_sub_integral_of_hasDerivAt
import Definitions.Def_PoleReader
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- **The Abel bridge with an explicit derivative.** If `F` has derivative `F′` at every point of `[1, D]`, `F′` is
continuous there, and `F(1) = F(D) = 0`, then `Σ_{n ≤ D} F(n) Λ(n) − ∫₁^D F = −∫₁^D errP(t) F′(t) dt`.
Proof path: the form the far pairing's kernel `t^(-1/2) X(log t)` needs (it is only differentiable for `t > 0`). -/
@[blueprint "thm:rh-onesided-sum-vonmangoldt-sub-integral-of-hasderivat"]
theorem sum_vonMangoldt_sub_integral_of_hasDerivAt (F F' : ℝ → ℝ) {D : ℝ} (h1D : 1 ≤ D)
    (hd : ∀ t ∈ Icc (1 : ℝ) D, HasDerivAt F (F' t) t) (hc : ContinuousOn F' (Icc (1 : ℝ) D))
    (hF'm : Measurable F') (hF1 : F 1 = 0) (hFD : F D = 0) :
    (∑ k ∈ Finset.Icc 1 ⌊D⌋₊, F k * Λ k) - ∫ t in (1 : ℝ)..D, F t
      = -∫ t in (1 : ℝ)..D, errP t * F' t := by p2m_exact_reverting @P2MW.S_RH_OneSided_sum_vonMangoldt_sub_integral_of_hasDerivAt.solution

end

end RH.OneSided
