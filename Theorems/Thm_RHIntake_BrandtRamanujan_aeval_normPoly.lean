-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.aeval_normPoly
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_aeval_normPoly
import Definitions.Def_U64_RamanujanOfToric
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

/-- In a commutative ring, `s t = ℓ` gives `R(s + t) = P(s) P(t)`. On the proof path: with `s, t` the two roots of
`x² − μx + ℓ` it turns `R(μ) = 0` into `P(α) = 0` for a root `α`. -/
@[blueprint "thm:rhintake-brandtramanujan-aeval-normpoly"]
theorem aeval_normPoly {S : Type*} [CommRing S] (ℓ : ℤ) (P : ℤ[X]) (s t : S) (hst : s * t = ℓ) :
    aeval (s + t) (normPoly ℓ P) = aeval s P * aeval t P := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_aeval_normPoly.solution

end

end RHIntake.BrandtRamanujan
