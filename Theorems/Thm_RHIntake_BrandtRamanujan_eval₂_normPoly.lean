-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.eval₂_normPoly
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_eval₂_normPoly
import Definitions.Def_U64_RamanujanOfToric
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

@[blueprint "thm:rhintake-brandtramanujan-eval-normpoly"]
theorem eval₂_normPoly {S : Type*} [CommRing S] (ℓ : ℤ) (P : ℤ[X]) (s t : S) (hst : s * t = ℓ) :
    (normPoly ℓ P).eval₂ (Int.castRingHom S) (s + t) =
      P.eval₂ (Int.castRingHom S) s * P.eval₂ (Int.castRingHom S) t := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_eval₂_normPoly.solution

end

end RHIntake.BrandtRamanujan
