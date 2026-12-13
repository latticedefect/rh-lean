-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.aeval_eq_normA_normC
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_aeval_eq_normA_normC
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

@[blueprint "thm:rhintake-brandtramanujan-aeval-eq-norma-normc"]
theorem aeval_eq_normA_normC {S : Type*} [CommRing S] (ℓ : ℤ) (P : ℤ[X]) (s t : S) (hst : s * t = ℓ) :
    aeval s P = aeval (s + t) (normA ℓ P) + aeval (s + t) (normC ℓ P) * s := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_aeval_eq_normA_normC.solution

end

end RHIntake.BrandtRamanujan
