-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean@fadf030c (whole file; commit fadf030c, continuation margin arithmetic and the zero-free-region tool) :: RH.Bridge.HalfChain.Continuation.nonzero_of_common_signal_half
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean; laid out at the pin as module Plans.Nov01.BridgeHalfChain = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_HalfChain_Continuation_nonzero_of_common_signal_half
import Definitions.Def_RH_DoorsMisc_BridgeHalfChain
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Bridge.HalfChain.Continuation

noncomputable section
open Filter Asymptotics MeasureTheory
open scoped Topology
open RH.Bridge.Continuation

/-- With margin m = min(β − 1/2 − ω, σ) and ω > 0, suppose Lregular and R are analytic on Re s > β − m, H is analytic on Re s > 1/2 with ‖H s − 1‖ ≤ 1/2 there, f is locally integrable on (0, ∞) with rapid decay at 0+, J = O(x^(1/2 + c + ω)), J − f = O(x^(β + c − σ)), and Lregular(s)·mellin f (−(s+c)) = R(s)·exp((s − 5/6)²)·H s for Re s > max(β − m, 1). If Re ρ > β − m, Lregular ρ = R ρ · L ρ and R ρ ≠ 0, then L ρ ≠ 0. -/
@[blueprint "thm:rh-bridge-halfchain-continuation-nonzero-of-common-signal-half"]
theorem nonzero_of_common_signal_half (β ω σ c : ℝ) (hω : 0 < ω)
    (L Lregular R H : ℂ → ℂ) (J f : ℝ → ℂ)
    (hL : AnalyticOnNhd ℂ Lregular
      {s : ℂ | β - Supremum.continuationMargin_half β ω σ < s.re})
    (hR : AnalyticOnNhd ℂ R
      {s : ℂ | β - Supremum.continuationMargin_half β ω σ < s.re})
    (hH : AnalyticOnNhd ℂ H {s : ℂ | 1/2 < s.re})
    (hcontract : ∀ s : ℂ, 1/2 < s.re → ‖H s - 1‖ ≤ (1 / 2 : ℝ))
    (hlocal : LocallyIntegrableOn f (Set.Ioi 0))
    (hzero : RapidDecayAtZero f)
    (hJ : J =O[atTop] (fun x : ℝ => x ^ (1/2 + c + ω)))
    (herror : (fun x => J x - f x) =O[atTop]
      (fun x : ℝ => x ^ (β + c - σ)))
    (heq : ∀ s : ℂ, max (β - Supremum.continuationMargin_half β ω σ) 1 < s.re →
      Lregular s * signalMellin f c s = R s * gaussianMultiplier H s)
    {ρ : ℂ} (hρ : β - Supremum.continuationMargin_half β ω σ < ρ.re)
    (hregular : Lregular ρ = R ρ * L ρ) (hRρ : R ρ ≠ 0) : L ρ ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Bridge_HalfChain_Continuation_nonzero_of_common_signal_half.solution

end

end RH.Bridge.HalfChain.Continuation
