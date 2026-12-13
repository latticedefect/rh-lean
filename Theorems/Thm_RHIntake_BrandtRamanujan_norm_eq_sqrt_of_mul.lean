-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.norm_eq_sqrt_of_mul
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_norm_eq_sqrt_of_mul
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

@[blueprint "thm:rhintake-brandtramanujan-norm-eq-sqrt-of-mul"]
theorem norm_eq_sqrt_of_mul {α β : ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hαβ : α * β = ℓ) (hα : ‖α‖ = Real.sqrt ℓ) :
    ‖β‖ = Real.sqrt ℓ := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_norm_eq_sqrt_of_mul.solution

end

end RHIntake.BrandtRamanujan
