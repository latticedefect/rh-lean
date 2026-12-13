-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.eq_conj_iff_norm_eq_sqrt
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_eq_conj_iff_norm_eq_sqrt
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

/-- For `α β : ℂ` with `α β = ℓ > 0`: `β = ᾱ` exactly when `|α| = √ℓ`. On the proof path: the two roots `α, ℓ/α` of
`x² − T_ℓ x + ℓ` are exchanged by the twist; under the Weil bound the twist is complex conjugation, and then
`T_ℓ = α + ᾱ` is real with `|T_ℓ| ≤ 2√ℓ`. -/
@[blueprint "thm:rhintake-brandtramanujan-eq-conj-iff-norm-eq-sqrt"]
theorem eq_conj_iff_norm_eq_sqrt {α β : ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hαβ : α * β = ℓ) :
    β = (starRingEnd ℂ) α ↔ ‖α‖ = Real.sqrt ℓ := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_eq_conj_iff_norm_eq_sqrt.solution

end

end RHIntake.BrandtRamanujan
