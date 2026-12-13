-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.WiringAuto.door_202.in5
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_WiringAuto_door_202_in5
import Definitions.Def_RH_Thesis_Fib_PFLevel
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `a` of the door `RH.WiringAuto.door_202`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-wiringauto-door-202-in5"]
theorem RH.TieOut.Door.WiringAuto.door_202.in5 (h : RiemannHypothesis) :
    ∀ {x₀ : ℝ}, 1 < x₀ → RH.Thesis.Fib.PFLevel x₀ → ∀ (s : ℂ), 1 / 2 < s.re → RH.Thesis.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_WiringAuto_door_202_in5.solution

end
