-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero.in1
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_Hammer_DeBruijnWired_RH_Plans_FillM13_rh_of_lambdaT_le_zero_in1
import Definitions.Def_RH_Jensen_DeBruijnWired
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `h` of the door `RH.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-hammer-debruijnwired-rh-plans-fillm13-rh-of-lambdat-le-zero-in1"]
theorem RH.TieOut.Door.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero.in1 (h : RiemannHypothesis) :
    (∃ (s : ℝ), RH.Thesis.Polya.RealRooted s) → RH.Hammer.DeBruijnWired.RH.Plans.FillM13.LambdaT ≤ 0 := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_Hammer_DeBruijnWired_RH_Plans_FillM13_rh_of_lambdaT_le_zero_in1.solution

end
