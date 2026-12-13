-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.riemannHypothesis_of_re_logDeriv_xi_nonneg.in0
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_riemannHypothesis_of_re_logDeriv_xi_nonneg_in0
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

/-- `RiemannHypothesis` gives the hypothesis `h` of the door `riemannHypothesis_of_re_logDeriv_xi_nonneg`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-riemannhypothesis-of-re-logderiv-xi-nonneg-in0"]
theorem RH.TieOut.Door.riemannHypothesis_of_re_logDeriv_xi_nonneg.in0 (h : RiemannHypothesis) :
    ∀ (s : ℂ), 1 / 2 < s.re → RH.Thesis.Xi.xi s ≠ 0 → 0 ≤ (logDeriv RH.Thesis.Xi.xi s).re := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_riemannHypothesis_of_re_logDeriv_xi_nonneg_in0.solution

end
