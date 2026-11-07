-- GENERATED statement from intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean@b2b26efd (whole file; commit b2b26efd, the E8 fold on the lines Re = D/4: rh_of_foldStep, rh_of_rungDefinite, foldStep_iff_rh) :: RH.FoldOrbits.threeAxes_merge_iff
-- (intake copy intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean; laid out at the pin as module Plans.Nov03.FoldOrbits = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldOrbits_threeAxes_merge_iff
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.FoldOrbits

section
open Complex

/-- 1/2 = D/4 iff D = 2, D/4 = spinAxis D iff D = 2, and 1/2 = spinAxis D iff D = 2. -/
@[blueprint "thm:rh-foldorbits-threeaxes-merge-iff"]
theorem threeAxes_merge_iff (D : ℝ) :
    (1 / 2 = D / 4 ↔ D = 2) ∧ (D / 4 = spinAxis D ↔ D = 2) ∧ (1 / 2 = spinAxis D ↔ D = 2) := by p2m_exact_reverting @P2MW.S_RH_FoldOrbits_threeAxes_merge_iff.solution

end

end RH.FoldOrbits
