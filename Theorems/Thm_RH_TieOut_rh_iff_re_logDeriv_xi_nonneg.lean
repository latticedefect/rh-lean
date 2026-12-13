-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.rh_iff_re_logDeriv_xi_nonneg
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_rh_iff_re_logDeriv_xi_nonneg
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `rh_iff_re_logDeriv_xi_nonneg`; its other side comes from `RiemannHypothesis`. On the proof path it ties `rh_iff_re_logDeriv_xi_nonneg` to the root's statement. -/
@[blueprint "thm:rh-tieout-rh-iff-re-logderiv-xi-nonneg"]
theorem RH.TieOut.rh_iff_re_logDeriv_xi_nonneg (h : RiemannHypothesis) :
    ∀ (s : ℂ), 1 / 2 < s.re → RH.Thesis.Xi.xi s ≠ 0 → 0 ≤ (logDeriv RH.Thesis.Xi.xi s).re := by p2m_exact_reverting @P2MW.S_RH_TieOut_rh_iff_re_logDeriv_xi_nonneg.solution

end
