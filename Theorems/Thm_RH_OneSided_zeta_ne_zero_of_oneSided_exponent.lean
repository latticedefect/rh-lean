-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/RieszDoor.lean@4fe016ac (lines 7-160; commit 4fe016ac, the Riesz door at every order) :: RH.OneSided.zeta_ne_zero_of_oneSided_exponent
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/RieszDoor.lean; laid out at the pin as module Plans.Nov15.RieszDoor = config preamble + lines 7-160 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_zeta_ne_zero_of_oneSided_exponent
import Definitions.Def_RieszReader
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
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- **A one-sided bound at one exponent gives a zero-free half-plane.** For any order `k`, one sign `σ` and one `e > 0`:
if `σ · errK k x ≤ C · x^(k + ½ + e)` for all large `x`, then `ζ` has no zero on `Re s > ½ + e`.
Proof path: the Riesz door at a fixed exponent; it feeds every statement whose hypothesis is a zero-free half-plane
(the fold step, the rungs, the de Bruijn statements `…_of_sevenEighths`). -/
@[blueprint "thm:rh-onesided-zeta-ne-zero-of-onesided-exponent"]
theorem zeta_ne_zero_of_oneSided_exponent (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + e))
    (s : ℂ) (hs : 1 / 2 + e < s.re) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_OneSided_zeta_ne_zero_of_oneSided_exponent.solution

end

end RH.OneSided
