-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/PoleReader.lean@ecb784d8 (lines 7-134; commit ecb784d8, the same door for the pole-compensated error) :: RH.OneSided.zeta_ne_zero_of_oneSided_dilAvgP
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/PoleReader.lean; laid out at the pin as module Plans.Nov15.PoleReader = config preamble + lines 7-134 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_zeta_ne_zero_of_oneSided_dilAvgP
import Definitions.Def_DilationDoor
import Definitions.Def_PoleReader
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

/-- **The dilation-average door for `ψ(x) − x`.** For a continuous weight `k` on `[1, w]`, `1 < w < 2`, one sign and one
exponent `e > 0`: if `σ · dilAvgP k w x ≤ C · x^(½ + e)` for all large `x`, then `ζ(s) ≠ 0` wherever `Re s > ½ + e` and
`dilMult k w s ≠ 0`. Proof path: the reader of the Weil form's far pairing is a dilation average of `ψ(x) − x`. -/
@[blueprint "thm:rh-onesided-zeta-ne-zero-of-onesided-dilavgp"]
theorem zeta_ne_zero_of_oneSided_dilAvgP (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * dilAvgP k w x ≤ C * x ^ (1 / 2 + e))
    (s : ℂ) (hs : 1 / 2 + e < s.re) (hK : dilMult k w s ≠ 0) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_OneSided_zeta_ne_zero_of_oneSided_dilAvgP.solution

end

end RH.OneSided
