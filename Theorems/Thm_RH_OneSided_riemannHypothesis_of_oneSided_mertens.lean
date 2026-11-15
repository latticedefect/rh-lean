-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/MertensOneSided.lean@9b8df538 (lines 6-159; commit 9b8df538, the one-sided Mertens door) :: RH.OneSided.riemannHypothesis_of_oneSided_mertens
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/MertensOneSided.lean; laid out at the pin as module Plans.Nov15.MertensOneSided = config preamble + lines 6-159 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_riemannHypothesis_of_oneSided_mertens
import Definitions.Def_RH_Thesis_MoebiusDoor
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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

/-- **The one-sided Mertens door.** If for one sign `σ = ±1` and every `ε > 0`, `σ · M(x) ≤ C · x^(½ + ε)` for all large
`x`, then RH. Proof path: `rh_of_mertensSqrt` with its two-sided bound replaced by one sign. -/
@[blueprint "thm:rh-onesided-riemannhypothesis-of-onesided-mertens"]
theorem riemannHypothesis_of_oneSided_mertens (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * (mertens x : ℝ) ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_OneSided_riemannHypothesis_of_oneSided_mertens.solution

end

end RH.OneSided
