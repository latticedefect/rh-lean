-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/RieszDoor.lean@4fe016ac (lines 7-160; commit 4fe016ac, the Riesz door at every order) :: RH.OneSided.riemannHypothesis_of_oneSided_riesz
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/RieszDoor.lean; laid out at the pin as module Plans.Nov15.RieszDoor = config preamble + lines 7-160 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_riemannHypothesis_of_oneSided_riesz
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

/-- **The Riesz door.** For any order `k`: if for one sign `σ = ±1` and every `ε > 0` the `k`-fold integral of the sharp
error `Σ_{n ≤ x} (Λ(n) − 1)` satisfies `σ · errK k x ≤ C · x^(k + ½ + ε)` for all large `x`, then RH.
Proof path: Seth Schultz's V305 premise (one fixed sign of a reader of `Λ − 1`) with the kernel smoothed by `k` integrations,
the smoothing a sharp ball in `2k` further dimensions gives; the multiplier `1/(s(s+1)⋯(s+k))` has no zeros. -/
@[blueprint "thm:rh-onesided-riemannhypothesis-of-onesided-riesz"]
theorem riemannHypothesis_of_oneSided_riesz (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + ε)) : RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_OneSided_riemannHypothesis_of_oneSided_riesz.solution

end

end RH.OneSided
