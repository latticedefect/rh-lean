-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.PencilGaps.Wire.riemannHypothesis_of_eichlerGram_sectors_no_harch.in4
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_PencilGaps_Wire_riemannHypothesis_of_eichlerGram_sectors_no_harch_in4
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_WeilParity_WeilCriterion
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `hW` of the door `RH.PencilGaps.Wire.riemannHypothesis_of_eichlerGram_sectors_no_harch`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-pencilgaps-wire-riemannhypothesis-of-eichlergram-sectors-no-harch-in4"]
theorem RH.TieOut.Door.PencilGaps.Wire.riemannHypothesis_of_eichlerGram_sectors_no_harch.in4 (h : RiemannHypothesis) :
    ∀ {p q : ℕ} (B : RH.BrandtTower p) (B' : RH.BrandtTower q), RH.WeilParity.WeilCriterion := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_PencilGaps_Wire_riemannHypothesis_of_eichlerGram_sectors_no_harch_in4.solution

end
