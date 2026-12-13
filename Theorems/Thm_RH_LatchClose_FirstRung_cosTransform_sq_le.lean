-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung) :: RH.LatchClose.FirstRung.cosTransform_sq_le
-- (intake copy intake/raw/plans_2026-11-20/level_join/FirstRung.lean; laid out at the pin as module Plans.Nov20.FirstRung = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_FirstRung_cosTransform_sq_le
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.LatchClose.FirstRung

noncomputable section
open MeasureTheory Set RH.Thesis RH.BrandtLatch RH.BoundGivesHeat
open scoped ArithmeticFunction

/-- **Low frequencies.** For an even pole-free `v` vanishing outside `|w| ≤ a ≤ 1` and `0 ≤ τ ≤ T`:
`v̂(τ)² ≤ 2a ((T²/2 + 1/4) a²)² ∫ v²`. The pole-free condition is `∫ v cosh(w/2) = 0`, so
`v̂(τ) = ∫ v (cos τw − cosh(w/2))` and the kernel is `O((τ² + 1/2) w²)`. Proof path: it bounds the negative part of the
archimedean term on the first rung. -/
@[blueprint "thm:rh-latchclose-firstrung-costransform-sq-le"]
theorem cosTransform_sq_le {v : ℝ → ℝ} {a : ℝ} (hc : Continuous v) (hcs : HasCompactSupport v)
    (hs : ∀ u, a < |u| → v u = 0) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (heven : ∀ w, v (-w) = v w)
    (hm : poleMoment v = 0) {τ T : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) :
    cosTransform v τ ^ 2 ≤ (2 * a * ((T ^ 2 / 2 + 1 / 4) * a ^ 2) ^ 2) * ∫ w, v w ^ 2 := by p2m_exact_reverting @P2MW.S_RH_LatchClose_FirstRung_cosTransform_sq_le.solution

end

end RH.LatchClose.FirstRung
