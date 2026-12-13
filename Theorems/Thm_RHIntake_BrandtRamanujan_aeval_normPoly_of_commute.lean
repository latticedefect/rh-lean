-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.aeval_normPoly_of_commute
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_aeval_normPoly_of_commute
import Definitions.Def_U64_RamanujanOfToric
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Commute.Defs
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

open scoped IsMulCommutative in
/-- In any ring, commuting `s, t` with `s t = ℓ` give `R(s + t) = P(s) P(t)`. On the proof path: with `s = σ` and
`t = ℓσ⁻¹` in the endomorphisms of the torsion of a Jacobian, `R(T_ℓ) = P(σ) P(ℓσ⁻¹)`. -/
@[blueprint "thm:rhintake-brandtramanujan-aeval-normpoly-of-commute"]
theorem aeval_normPoly_of_commute {E : Type*} [Ring E] (ℓ : ℤ) (P : ℤ[X]) (s t : E)
    (hc : Commute s t) (hst : s * t = ℓ) :
    aeval (s + t) (normPoly ℓ P) = aeval s P * aeval t P := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_aeval_normPoly_of_commute.solution

end

end RHIntake.BrandtRamanujan
