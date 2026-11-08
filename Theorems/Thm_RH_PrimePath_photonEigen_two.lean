-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean@a6d663e4 (whole file; commit a6d663e4, the path the primes take down the rungs: two copies of the primes per rung, their mirror and merge at rung 2, the summability edge sigma > 1, the photon eigenvalue and the Ramanujan edge) :: RH.PrimePath.photonEigen_two
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean; laid out at the pin as module Plans.Nov07.PrimePath = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PrimePath_photonEigen_two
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

/-- At rung 2, `p^{D/4} + p^{1 − D/4}` is `2√p`. Proof path: the rung route; at rung 2 the photon's eigenvalue is the Ramanujan bound `2√p`. -/
@[blueprint "thm:rh-primepath-photoneigen-two"]
theorem photonEigen_two (p : ℕ) : photonEigen 2 p = 2 * Real.sqrt p := by p2m_exact_reverting @P2MW.S_RH_PrimePath_photonEigen_two.solution

end

end RH.PrimePath
