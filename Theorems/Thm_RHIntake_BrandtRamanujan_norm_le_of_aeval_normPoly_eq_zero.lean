-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.norm_le_of_aeval_normPoly_eq_zero
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_norm_le_of_aeval_normPoly_eq_zero
import Definitions.Def_U64_RamanujanOfToric
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

/-- If every complex root of `P` has absolute value `√ℓ` and `R(μ) = 0`, then `|μ| ≤ 2√ℓ`. On the proof path: the last
step from the Weil polynomial of `X₀(q)` mod `ℓ` to the Ramanujan bound for `B(ℓ)`. -/
@[blueprint "thm:rhintake-brandtramanujan-norm-le-of-aeval-normpoly-eq-zero"]
theorem norm_le_of_aeval_normPoly_eq_zero (ℓ : ℕ) (hℓ : 0 < ℓ) (P : ℤ[X])
    (hP : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ)
    (μ : ℂ) (h : aeval μ (normPoly ℓ P) = 0) :
    ‖μ‖ ≤ 2 * Real.sqrt ℓ := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_norm_le_of_aeval_normPoly_eq_zero.solution

end

end RHIntake.BrandtRamanujan
