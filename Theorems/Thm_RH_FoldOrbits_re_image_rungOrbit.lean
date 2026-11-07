-- GENERATED statement from intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean@b2b26efd (whole file; commit b2b26efd, the E8 fold on the lines Re = D/4: rh_of_foldStep, rh_of_rungDefinite, foldStep_iff_rh) :: RH.FoldOrbits.re_image_rungOrbit
-- (intake copy intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean; laid out at the pin as module Plans.Nov03.FoldOrbits = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldOrbits_re_image_rungOrbit
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs

namespace RH.FoldOrbits

section
open Complex

/-- The set of real parts of points of rungOrbit D ρ equals orbitLines D (Re ρ). -/
@[blueprint "thm:rh-foldorbits-re-image-rungorbit"]
theorem re_image_rungOrbit (D : ℝ) (ρ : ℂ) :
    (fun w : ℂ => w.re) '' rungOrbit D ρ = orbitLines D ρ.re := by p2m_exact_reverting @P2MW.S_RH_FoldOrbits_re_image_rungOrbit.solution

end

end RH.FoldOrbits
