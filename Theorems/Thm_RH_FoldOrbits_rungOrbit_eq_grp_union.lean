-- GENERATED statement from intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean@b2b26efd (whole file; commit b2b26efd, the E8 fold on the lines Re = D/4: rh_of_foldStep, rh_of_rungDefinite, foldStep_iff_rh) :: RH.FoldOrbits.rungOrbit_eq_grp_union
-- (intake copy intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean; laid out at the pin as module Plans.Nov03.FoldOrbits = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldOrbits_rungOrbit_eq_grp_union
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs

namespace RH.FoldOrbits

section
open Complex

/-- rungOrbit D ρ = grpOrbit D ρ ∪ grpOrbit D (1 − ρ). -/
@[blueprint "thm:rh-foldorbits-rungorbit-eq-grp-union"]
theorem rungOrbit_eq_grp_union (D : ℝ) (ρ : ℂ) :
    rungOrbit D ρ = grpOrbit D ρ ∪ grpOrbit D (1 - ρ) := by p2m_exact_reverting @P2MW.S_RH_FoldOrbits_rungOrbit_eq_grp_union.solution

end

end RH.FoldOrbits
