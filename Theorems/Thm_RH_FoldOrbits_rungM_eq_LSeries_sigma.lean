-- GENERATED statement from intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean@b2b26efd (whole file; commit b2b26efd, the E8 fold on the lines Re = D/4: rh_of_foldStep, rh_of_rungDefinite, foldStep_iff_rh) :: RH.FoldOrbits.rungM_eq_LSeries_sigma
-- (intake copy intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean; laid out at the pin as module Plans.Nov03.FoldOrbits = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldOrbits_rungM_eq_LSeries_sigma
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LSeries.Basic

namespace RH.FoldOrbits

section
open Complex

/-- For natural k ≥ 1 and Re w > k, rungM (2k) w equals the L-series of n ↦ σ_(k−1)(n) at w. -/
@[blueprint "thm:rh-foldorbits-rungm-eq-lseries-sigma"]
theorem rungM_eq_LSeries_sigma (k : ℕ) (hk : 1 ≤ k) {w : ℂ} (hw : (k : ℝ) < w.re) :
    rungM (2 * (k : ℝ)) w = LSeries (fun n : ℕ => ((ArithmeticFunction.sigma (k - 1) n : ℕ) : ℂ)) w := by p2m_exact_reverting @P2MW.S_RH_FoldOrbits_rungM_eq_LSeries_sigma.solution

end

end RH.FoldOrbits
