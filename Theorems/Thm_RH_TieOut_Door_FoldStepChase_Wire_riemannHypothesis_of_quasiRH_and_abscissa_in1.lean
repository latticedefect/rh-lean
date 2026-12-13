-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_abscissa.in1
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_FoldStepChase_Wire_riemannHypothesis_of_quasiRH_and_abscissa_in1
import Definitions.Def_FoldStep
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `h` of the door `RH.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_abscissa`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-foldstepchase-wire-riemannhypothesis-of-quasirh-and-abscissa-in1"]
theorem RH.TieOut.Door.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_abscissa.in1 (h : RiemannHypothesis) :
    (∃ θ < 1, RH.FoldStepChase.ZeroFreeAbove θ) →
      ∀ (c : ℝ), 1 / 2 < c → c < 1 → RH.FoldStepChase.ZeroFreeAbove c → ∃ θ < c, RH.FoldStepChase.ZeroFreeAbove θ := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_FoldStepChase_Wire_riemannHypothesis_of_quasiRH_and_abscissa_in1.solution

end
