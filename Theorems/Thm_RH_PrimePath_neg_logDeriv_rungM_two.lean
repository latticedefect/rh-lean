-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean@a6d663e4 (whole file; commit a6d663e4, the path the primes take down the rungs: two copies of the primes per rung, their mirror and merge at rung 2, the summability edge sigma > 1, the photon eigenvalue and the Ramanujan edge) :: RH.PrimePath.neg_logDeriv_rungM_two
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean; laid out at the pin as module Plans.Nov07.PrimePath = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PrimePath_neg_logDeriv_rungM_two
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Basic

namespace RH.PrimePath

section
open Complex RH.FoldOrbits
open scoped ArithmeticFunction.vonMangoldt

/-- For `Re w > 1`, `−M_2'/M_2(w) = 2 L(Λ, w)`. Proof path: the rung route; at rung 2 the prime sum is twice that of `ζ`, the factor 2 of the prime sum in the Weil form. -/
@[blueprint "thm:rh-primepath-neg-logderiv-rungm-two"]
theorem neg_logDeriv_rungM_two {w : ℂ} (h1 : 1 < w.re) :
    -logDeriv (rungM 2) w = 2 * LSeries (fun n => (Λ n : ℂ)) w := by p2m_exact_reverting @P2MW.S_RH_PrimePath_neg_logDeriv_rungM_two.solution

end

end RH.PrimePath
