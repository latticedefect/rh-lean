-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.WalkAngle.TwoPrimes.riemannHypothesis_of_real_hecke_two_three.in0
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_WalkAngle_TwoPrimes_riemannHypothesis_of_real_hecke_two_three_in0
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `h` of the door `RH.WalkAngle.TwoPrimes.riemannHypothesis_of_real_hecke_two_three`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-walkangle-twoprimes-riemannhypothesis-of-real-hecke-two-three-in0"]
theorem RH.TieOut.Door.WalkAngle.TwoPrimes.riemannHypothesis_of_real_hecke_two_three.in0 (h : RiemannHypothesis) :
    ∀ (ρ : ℂ),
      RH.Thesis.IsNontrivialZero ρ →
        ((↑2 : ℂ) ^ ρ + (↑2 : ℂ) ^ (1 - ρ)).im = 0 ∧ ((↑3 : ℂ) ^ ρ + (↑3 : ℂ) ^ (1 - ρ)).im = 0 := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_WalkAngle_TwoPrimes_riemannHypothesis_of_real_hecke_two_three_in0.solution

end
