-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean@9b8df538 (lines 7-300; commit 9b8df538, the sharp reader and its Mellin relation) :: RH.OneSided.riemannHypothesis_of_oneSided_sharp
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean; laid out at the pin as module Plans.Nov15.RieszReader = config preamble + lines 7-300 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_riemannHypothesis_of_oneSided_sharp
import Definitions.Def_RieszReader
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- **The sharp case (order 0): a one-sided bound on `Σ_{n ≤ x} (Λ(n) − 1)` gives RH.** If for one sign `σ` and every
`ε > 0`, `σ · (ψ(x) − ⌊x⌋) ≤ C · x^(½ + ε)` for all large `x`, then RH. Proof path: Landau's one-sided theorem for the
prime sum, the sharp-cutoff case of the Riesz door. -/
@[blueprint "thm:rh-onesided-riemannhypothesis-of-onesided-sharp"]
theorem riemannHypothesis_of_oneSided_sharp (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * err0 x ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_OneSided_riemannHypothesis_of_oneSided_sharp.solution

end

end RH.OneSided
