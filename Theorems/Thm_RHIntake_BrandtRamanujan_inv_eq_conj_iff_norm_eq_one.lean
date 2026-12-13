-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.inv_eq_conj_iff_norm_eq_one
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_inv_eq_conj_iff_norm_eq_one
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

/-- For `t ≠ 0`: `t⁻¹ = t̄` exactly when `|t| = 1`. On the proof path: with `t = α/√ℓ` the normalised Frobenius root, the
twist `t ↦ 1/t` (Frobenius ↔ Verschiebung, `α ↦ ℓ/α`) is complex conjugation exactly when Ramanujan holds at `ℓ`. -/
@[blueprint "thm:rhintake-brandtramanujan-inv-eq-conj-iff-norm-eq-one"]
theorem inv_eq_conj_iff_norm_eq_one {t : ℂ} (ht : t ≠ 0) : t⁻¹ = (starRingEnd ℂ) t ↔ ‖t‖ = 1 := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_inv_eq_conj_iff_norm_eq_one.solution

end

end RHIntake.BrandtRamanujan
