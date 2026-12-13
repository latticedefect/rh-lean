-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.Bootstrap.Winding.riemannHypothesis_of_winding_bound.in0
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_Bootstrap_Winding_riemannHypothesis_of_winding_bound_in0
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `h` of the door `RH.Bootstrap.Winding.riemannHypothesis_of_winding_bound`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-bootstrap-winding-riemannhypothesis-of-winding-bound-in0"]
theorem RH.TieOut.Door.Bootstrap.Winding.riemannHypothesis_of_winding_bound.in0 (h : RiemannHypothesis) :
    ∀ (ρ : ℂ),
      RH.Thesis.IsNontrivialZero ρ →
        ∃ (ℓ : ℝ), 1 < ℓ ∧ ∃ (C : ℝ), ∀ (k : ℕ), ‖((↑ℓ : ℂ) ^ ρ) ^ k + ((↑ℓ : ℂ) ^ (1 - ρ)) ^ k‖ ≤ C * √ℓ ^ k := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_Bootstrap_Winding_riemannHypothesis_of_winding_bound_in0.solution

end
