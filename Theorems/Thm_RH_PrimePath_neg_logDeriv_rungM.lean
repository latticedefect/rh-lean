-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean@a6d663e4 (whole file; commit a6d663e4, the path the primes take down the rungs: two copies of the primes per rung, their mirror and merge at rung 2, the summability edge sigma > 1, the photon eigenvalue and the Ramanujan edge) :: RH.PrimePath.neg_logDeriv_rungM
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean; laid out at the pin as module Plans.Nov07.PrimePath = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PrimePath_neg_logDeriv_rungM
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Algebra.Group.Defs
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

/-- Where `Re w > 1` and `Re(w − D/2 + 1) > 1`, `−M_D'/M_D(w) = L(Λ, w) + L(Λ, w − D/2 + 1)`. Proof path: the rung route; the prime sum carried by the rung function, two copies of the primes. -/
@[blueprint "thm:rh-primepath-neg-logderiv-rungm"]
theorem neg_logDeriv_rungM (D : ℝ) {w : ℂ} (h1 : 1 < w.re) (h2 : 1 < (w - (D : ℂ) / 2 + 1).re) :
    -logDeriv (rungM D) w =
      LSeries (fun n => (Λ n : ℂ)) w + LSeries (fun n => (Λ n : ℂ)) (w - (D : ℂ) / 2 + 1) := by p2m_exact_reverting @P2MW.S_RH_PrimePath_neg_logDeriv_rungM.solution

end

end RH.PrimePath
