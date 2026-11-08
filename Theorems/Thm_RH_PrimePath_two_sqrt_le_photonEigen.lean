-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean@a6d663e4 (whole file; commit a6d663e4, the path the primes take down the rungs: two copies of the primes per rung, their mirror and merge at rung 2, the summability edge sigma > 1, the photon eigenvalue and the Ramanujan edge) :: RH.PrimePath.two_sqrt_le_photonEigen
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean; laid out at the pin as module Plans.Nov07.PrimePath = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PrimePath_two_sqrt_le_photonEigen
import Definitions.Def_RH_Rung_PrimePath
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace RH.PrimePath

section
open Complex
open scoped ArithmeticFunction.vonMangoldt

/-- For `p > 0` and every `D`, `2√p ≤ p^{D/4} + p^{1 − D/4}`. Proof path: the rung route; the photon's eigenvalue never falls below the Ramanujan bound. -/
@[blueprint "thm:rh-primepath-two-sqrt-le-photoneigen"]
theorem two_sqrt_le_photonEigen (D : ℝ) {p : ℕ} (hp : 0 < p) : 2 * Real.sqrt p ≤ photonEigen D p := by p2m_exact_reverting @P2MW.S_RH_PrimePath_two_sqrt_le_photonEigen.solution

end

end RH.PrimePath
