-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero.in1
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_Shot_zeta_ne_zero_of_selfAdjoint_of_noRealZero_in1
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `hreal` of the door `RH.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-shot-zeta-ne-zero-of-selfadjoint-of-norealzero-in1"]
theorem RH.TieOut.Door.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero.in1 (h : RiemannHypothesis) :
    (∀ (s : ℂ), riemannZeta s = 0 → 1 / 2 < s.re → (s * (1 - s)).im = 0) →
      ∀ (σ : ℝ), 1 / 2 < σ → σ < 1 → riemannZeta (↑σ : ℂ) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_Shot_zeta_ne_zero_of_selfAdjoint_of_noRealZero_in1.solution

end
