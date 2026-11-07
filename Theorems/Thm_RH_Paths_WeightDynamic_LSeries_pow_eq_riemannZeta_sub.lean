-- GENERATED statement from intake/raw/plans_2026-11-01/paths/WeightDynamic.lean@1ff5e1db (whole file; commit 1ff5e1db, L(n^j,s), L(sigma_j,s) and the shifted zero copies) :: RH.Paths.WeightDynamic.LSeries_pow_eq_riemannZeta_sub
-- (intake copy intake/raw/plans_2026-11-01/paths/WeightDynamic.lean; laid out at the pin as module Plans.Nov01.WeightDynamic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_WeightDynamic_LSeries_pow_eq_riemannZeta_sub
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Paths.WeightDynamic

section
open Complex

/-- For Re s > j + 1, the L-series of n ↦ n^j at s equals ζ(s - j). -/
@[blueprint "thm:rh-paths-weightdynamic-lseries-pow-eq-riemannzeta-sub"]
theorem LSeries_pow_eq_riemannZeta_sub (j : ℕ) {s : ℂ} (hs : (j : ℝ) + 1 < s.re) :
    LSeries (fun n => (n : ℂ) ^ j) s = riemannZeta (s - j) := by p2m_exact_reverting @P2MW.S_RH_Paths_WeightDynamic_LSeries_pow_eq_riemannZeta_sub.solution

end

end RH.Paths.WeightDynamic
