-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/DilationDoor.lean@24957b1d (lines 6-380; commit 24957b1d, the door for averages of the sharp error over dilations) :: RH.OneSided.zeta_ne_zero_of_oneSided_dilAvg
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/DilationDoor.lean; laid out at the pin as module Plans.Nov15.DilationDoor = config preamble + lines 6-380 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_zeta_ne_zero_of_oneSided_dilAvg
import Definitions.Def_DilationDoor
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- **A one-sided bound on a dilation average gives no zero where its multiplier does not vanish.** For a continuous
weight `k` on `[1, w]`, `1 < w < 2`, one sign `σ` and one exponent `e > 0`: if `σ · dilAvg k w x ≤ C · x^(½ + e)` for all
large `x`, then `ζ(s) ≠ 0` at every `s` with `Re s > ½ + e` and `dilMult k w s ≠ 0`.
Proof path: the one-sided door for smooth-kernel readers of `Λ − 1`, which are averages of the sharp error over dilations;
the form Seth Schultz's V305 takes for a smooth kernel, and the reader of the Weil form's far pairing. -/
@[blueprint "thm:rh-onesided-zeta-ne-zero-of-onesided-dilavg"]
theorem zeta_ne_zero_of_oneSided_dilAvg (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * dilAvg k w x ≤ C * x ^ (1 / 2 + e))
    (s : ℂ) (hs : 1 / 2 + e < s.re) (hK : dilMult k w s ≠ 0) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_OneSided_zeta_ne_zero_of_oneSided_dilAvg.solution

end

end RH.OneSided
