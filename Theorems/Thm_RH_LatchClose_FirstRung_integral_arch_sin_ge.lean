-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung) :: RH.LatchClose.FirstRung.integral_arch_sin_ge
-- (intake copy intake/raw/plans_2026-11-20/level_join/FirstRung.lean; laid out at the pin as module Plans.Nov20.FirstRung = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_FirstRung_integral_arch_sin_ge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.LatchClose.FirstRung
local notation "L2" => Real.log 2

noncomputable section
open MeasureTheory Set RH.Thesis RH.BrandtLatch RH.BoundGivesHeat
open scoped ArithmeticFunction

/-- **The archimedean term of the deficit from below.** For an even pole-free `v` vanishing outside `|w| ≤ a ≤ 1`:
`∫₀^∞ v̂² sin²(τ log 2) k ≥ −K a⁵ ∫ v²` with `K = 582618627/64000 ≈ 9103.4`. `k` is at least `−5.39` on `[0, 5]`, at least
`k(5) ≥ −0.249` on `[5, 13/2]` and nonnegative beyond, and `v̂` is small on `[0, 13/2]` by `cosTransform_sq_le`. Proof
path: it is the only negative part of the deficit at `q = 2` on the rung. -/
@[blueprint "thm:rh-latchclose-firstrung-integral-arch-sin-ge"]
theorem integral_arch_sin_ge {v : ℝ → ℝ} {a : ℝ} (hc : Continuous v) (hcs : HasCompactSupport v)
    (hs : ∀ u, a < |u| → v u = 0) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (heven : ∀ w, v (-w) = v w)
    (hm : poleMoment v = 0)
    (hG : IntegrableOn (fun τ => cosTransform v τ ^ 2 * Real.sin (τ * L2) ^ 2 * archKernel τ) (Ioi 0)) :
    -(582618627 / 64000 * a ^ 5) * (∫ w, v w ^ 2)
      ≤ ∫ τ in Ioi 0, cosTransform v τ ^ 2 * Real.sin (τ * L2) ^ 2 * archKernel τ := by p2m_exact_reverting @P2MW.S_RH_LatchClose_FirstRung_integral_arch_sin_ge.solution

end

end RH.LatchClose.FirstRung
