-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean@fadf030c (whole file; commit fadf030c, continuation margin arithmetic and the zero-free-region tool) :: RH.Bridge.Continuation.nonzero_of_regularized_signal
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean; laid out at the pin as module Plans.Nov01.BridgeHalfChain = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_Continuation_nonzero_of_regularized_signal
import Definitions.Def_RH_DoorsMisc_BridgeHalfChain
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

namespace RH.Bridge.Continuation

noncomputable section
open Filter Asymptotics MeasureTheory
open scoped Topology

/-- Let Lregular, R, W be analytic on Re s > a, f locally integrable on (0, ∞) with f = O(x^(a+c)) at +∞ and rapid decay at 0+, and Lregular(s)·mellin f (−(s+c)) = R(s)·W(s) for Re s > max(a, b). If Re ρ > a, Lregular ρ = R ρ · L ρ, R ρ ≠ 0 and W ρ ≠ 0, then L ρ ≠ 0. -/
@[blueprint "thm:rh-bridge-continuation-nonzero-of-regularized-signal"]
theorem nonzero_of_regularized_signal (a b c : ℝ)
    (L Lregular R W : ℂ → ℂ) (f : ℝ → ℂ)
    (hL : AnalyticOnNhd ℂ Lregular {s : ℂ | a < s.re})
    (hR : AnalyticOnNhd ℂ R {s : ℂ | a < s.re})
    (hW : AnalyticOnNhd ℂ W {s : ℂ | a < s.re})
    (hlocal : LocallyIntegrableOn f (Set.Ioi 0))
    (htop : f =O[atTop] (fun x : ℝ => x ^ (a + c)))
    (hzero : RapidDecayAtZero f)
    (heq : ∀ s : ℂ, max a b < s.re →
      Lregular s * signalMellin f c s = R s * W s)
    {ρ : ℂ} (hρ : a < ρ.re)
    (hregular : Lregular ρ = R ρ * L ρ)
    (hRρ : R ρ ≠ 0) (hWρ : W ρ ≠ 0) : L ρ ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Bridge_Continuation_nonzero_of_regularized_signal.solution

end

end RH.Bridge.Continuation
