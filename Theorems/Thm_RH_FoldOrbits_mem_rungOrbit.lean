-- GENERATED statement from intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean@b2b26efd (whole file; commit b2b26efd, the E8 fold on the lines Re = D/4: rh_of_foldStep, rh_of_rungDefinite, foldStep_iff_rh) :: RH.FoldOrbits.mem_rungOrbit
-- (intake copy intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean; laid out at the pin as module Plans.Nov03.FoldOrbits = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldOrbits_mem_rungOrbit
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs

namespace RH.FoldOrbits

section
open Complex

/-- w ∈ rungOrbit D ρ iff w ∈ zetaOrbit ρ or w − (spinAxis D − 1/2) ∈ zetaOrbit ρ. -/
@[blueprint "thm:rh-foldorbits-mem-rungorbit"]
theorem mem_rungOrbit {D : ℝ} {ρ w : ℂ} :
    w ∈ rungOrbit D ρ ↔ w ∈ zetaOrbit ρ ∨ w - ((spinAxis D - 1 / 2 : ℝ) : ℂ) ∈ zetaOrbit ρ := by p2m_exact_reverting @P2MW.S_RH_FoldOrbits_mem_rungOrbit.solution

end

end RH.FoldOrbits
