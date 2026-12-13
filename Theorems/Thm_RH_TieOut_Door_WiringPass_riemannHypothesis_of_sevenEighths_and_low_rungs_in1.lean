-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.WiringPass.riemannHypothesis_of_sevenEighths_and_low_rungs.in1
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_WiringPass_riemannHypothesis_of_sevenEighths_and_low_rungs_in1
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `hlow` of the door `RH.WiringPass.riemannHypothesis_of_sevenEighths_and_low_rungs`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-wiringpass-riemannhypothesis-of-seveneighths-and-low-rungs-in1"]
theorem RH.TieOut.Door.WiringPass.riemannHypothesis_of_sevenEighths_and_low_rungs.in1 (h : RiemannHypothesis) :
    (∀ (s : ℂ), 7 / 8 < s.re → riemannZeta s ≠ 0) → ∀ (D : ℝ), 2 < D → D ≤ 7 / 2 → RH.FoldOrbits.RungDefinite D := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_WiringPass_riemannHypothesis_of_sevenEighths_and_low_rungs_in1.solution

end
