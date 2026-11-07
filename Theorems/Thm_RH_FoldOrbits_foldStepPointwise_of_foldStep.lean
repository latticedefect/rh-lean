-- GENERATED statement from intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean@b2b26efd (whole file; commit b2b26efd, the E8 fold on the lines Re = D/4: rh_of_foldStep, rh_of_rungDefinite, foldStep_iff_rh) :: RH.FoldOrbits.foldStepPointwise_of_foldStep
-- (intake copy intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean; laid out at the pin as module Plans.Nov03.FoldOrbits = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldOrbits_foldStepPointwise_of_foldStep
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Data.Complex.Basic

namespace RH.FoldOrbits

section
open Complex

/-- FoldStep implies FoldStepPointwise. -/
@[blueprint "thm:rh-foldorbits-foldsteppointwise-of-foldstep"]
theorem foldStepPointwise_of_foldStep (hF : FoldStep) : FoldStepPointwise := by p2m_exact_reverting @P2MW.S_RH_FoldOrbits_foldStepPointwise_of_foldStep.solution

end

end RH.FoldOrbits
