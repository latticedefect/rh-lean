-- GENERATED statement from intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean@b2b26efd (whole file; commit b2b26efd, the E8 fold on the lines Re = D/4: rh_of_foldStep, rh_of_rungDefinite, foldStep_iff_rh) :: RH.FoldOrbits.zeta_ne_zero_of_rh
-- (intake copy intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean; laid out at the pin as module Plans.Nov03.FoldOrbits = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldOrbits_zeta_ne_zero_of_rh
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.FoldOrbits

section
open Complex

/-- Assuming the Riemann Hypothesis, ζ(s) ≠ 0 whenever Re s ≥ 0 and Re s ≠ 1/2. -/
@[blueprint "thm:rh-foldorbits-zeta-ne-zero-of-rh"]
theorem zeta_ne_zero_of_rh (hRH : RiemannHypothesis) {s : ℂ} (h0 : 0 ≤ s.re) (hne : s.re ≠ 1 / 2) :
    riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_FoldOrbits_zeta_ne_zero_of_rh.solution

end

end RH.FoldOrbits
