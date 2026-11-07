-- GENERATED statement from intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean@b2b26efd (whole file; commit b2b26efd, the E8 fold on the lines Re = D/4: rh_of_foldStep, rh_of_rungDefinite, foldStep_iff_rh) :: RH.FoldOrbits.zeta_ne_zero_of_re_nonpos
-- (intake copy intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean; laid out at the pin as module Plans.Nov03.FoldOrbits = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldOrbits_zeta_ne_zero_of_re_nonpos
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.FoldOrbits

section
open Complex

/-- If Re s ≤ 0 and s is not of the form −2(n+1) for a natural n, then ζ(s) ≠ 0. -/
@[blueprint "thm:rh-foldorbits-zeta-ne-zero-of-re-nonpos"]
theorem zeta_ne_zero_of_re_nonpos {s : ℂ} (h : s.re ≤ 0) (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) :
    riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_FoldOrbits_zeta_ne_zero_of_re_nonpos.solution

end

end RH.FoldOrbits
