-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.HorizonWindow.rh_iff_zero_horizons_coincide
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_HorizonWindow_rh_iff_zero_horizons_coincide
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.HorizonWindow.rh_iff_zero_horizons_coincide`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.HorizonWindow.rh_iff_zero_horizons_coincide` to the root's statement. -/
@[blueprint "thm:rh-tieout-horizonwindow-rh-iff-zero-horizons-coincide"]
theorem RH.TieOut.HorizonWindow.rh_iff_zero_horizons_coincide (h : RiemannHypothesis) :
    ∀ (s : ℂ),
      riemannZeta s = 0 → (¬∃ (n : ℕ), s = -2 * ((↑n : ℂ) + 1)) → s ≠ 1 → ‖(↑2 : ℂ) ^ (-s)‖ = ‖(↑2 : ℂ) ^ (s - 1)‖ := by p2m_exact_reverting @P2MW.S_RH_TieOut_HorizonWindow_rh_iff_zero_horizons_coincide.solution

end
