-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/MertensOneSided.lean@9b8df538 (lines 6-159; commit 9b8df538, the one-sided Mertens door) :: RH.OneSided.zeta_ne_zero_of_oneSided_mertens_exponent
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/MertensOneSided.lean; laid out at the pin as module Plans.Nov15.MertensOneSided = config preamble + lines 6-159 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_zeta_ne_zero_of_oneSided_mertens_exponent
import Definitions.Def_RH_Thesis_MoebiusDoor
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open RH.Thesis.MoebiusDoor

/-- **One sign of `M(x)` at one exponent gives a zero-free half-plane**: if `σ · M(x) ≤ C · x^(½ + e)` for all large `x`,
then `ζ ≠ 0` on `Re s > ½ + e`. Proof path: the one-sided form of the Mertens door. -/
@[blueprint "thm:rh-onesided-zeta-ne-zero-of-onesided-mertens-exponent"]
theorem zeta_ne_zero_of_oneSided_mertens_exponent (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * (mertens x : ℝ) ≤ C * x ^ (1 / 2 + e))
    (s : ℂ) (hs : 1 / 2 + e < s.re) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_OneSided_zeta_ne_zero_of_oneSided_mertens_exponent.solution

end

end RH.OneSided
