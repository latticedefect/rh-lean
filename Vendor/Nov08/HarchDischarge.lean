-- VENDORED from intake/raw/plans_2026-11-08/loogle_connections/HarchDischarge.lean@8b655c1f (whole file; commit 8b655c1f, plans 2026-11-08/loogle connections: HarchDischarge): the module laid out at Gate A as Plans.Nov08.HarchDischarge, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Theorems.Thm_RH_FreeItems_archIntegrable_conv
import Theorems.Thm_RH_WeilParity_riemannHypothesis_of_sectors
import Theorems.Thm_RH_PencilGaps_riemannHypothesis_of_eichlerGram_sectors

-- rh-lean's own test (2026-11-08; Tom: "find hidden connections", "put the work intake folder with date").
-- Found by matching dag/routes.jsonl conclusions against door hypotheses (NOTES.md §2): the sealed
-- RH.FreeItems.archIntegrable_conv is the `harch` hypothesis of the sealed doors RH.WeilParity.riemannHypothesis_of_sectors
-- and RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors; neither route records it.
-- Checked 2026-11-08 at the pin with lean-lsp `lean_run_code` from the repository root: no errors;
-- `#print axioms sectors_no_harch`: [propext, Classical.choice, Quot.sound]. Intake only: not built, not in the DAG.
open RH.WeilParity

/-- `harch` of both sector doors, from `RH.FreeItems.archIntegrable_conv`. -/
example : ∀ (g : ℝ → ℝ), IsTest g → ArchIntegrable (conv g g) := fun _ hg => RH.FreeItems.archIntegrable_conv hg

/-- `RH.WeilParity.riemannHypothesis_of_sectors` without its `harch` hypothesis. -/
theorem sectors_no_harch_vendored (hW : WeilCriterion) (heven : EvenSectorPositive) (hodd : OddSectorPositive) :
    RiemannHypothesis :=
  RH.WeilParity.riemannHypothesis_of_sectors hW (fun _ hg => RH.FreeItems.archIntegrable_conv hg) heven hodd

#print axioms sectors_no_harch_vendored
