-- GENERATED statement from intake/raw/plans_2026-11-01/paths/WeightDynamic.lean@1ff5e1db (whole file; commit 1ff5e1db, L(n^j,s), L(sigma_j,s) and the shifted zero copies) :: RH.Paths.WeightDynamic.eisenstein_L
-- (intake copy intake/raw/plans_2026-11-01/paths/WeightDynamic.lean; laid out at the pin as module Plans.Nov01.WeightDynamic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_WeightDynamic_eisenstein_L
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Paths.WeightDynamic

section
open Complex

/-- For `j ≥ 1` and `Re s > j + 1`, the Eisenstein L-function `LSeries (σ_j) s = ζ(s) * ζ(s - j)`. -/
@[blueprint "thm:rh-paths-weightdynamic-eisenstein-l"]
theorem eisenstein_L (j : ℕ) (hj : 1 ≤ j) {s : ℂ} (hs : (j : ℝ) + 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.sigma j n : ℂ)) s = riemannZeta s * riemannZeta (s - j) := by p2m_exact_reverting @P2MW.S_RH_Paths_WeightDynamic_eisenstein_L.solution

end

end RH.Paths.WeightDynamic
