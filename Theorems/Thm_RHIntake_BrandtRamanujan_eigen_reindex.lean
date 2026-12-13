-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/BrandtRamanujanFLT.lean@41afb1ea7 (whole file; commit 41afb1ea7, plans 2026-11-16/brandt ramanujan: BrandtRamanujanFLT) :: RHIntake.BrandtRamanujan.eigen_reindex
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/BrandtRamanujanFLT.lean; laid out at the pin as module Plans.Nov16.BrandtRamanujanFLT = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_eigen_reindex
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

namespace RHIntake.BrandtRamanujan

section
open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra Matrix Polynomial ModularCurve CerednikDrinfeld

/-- Reindexing an eigenvector along an equivalence: if `B (e i) (e j) = 𝔅 i j` and `𝔅 v = μ v` with `v ≠ 0`, then
`B (v ∘ e⁻¹) = μ (v ∘ e⁻¹)` with `v ∘ e⁻¹ ≠ 0`. On the proof path: it carries a Brandt eigenvector on the class set to
the supersingular places. -/
@[blueprint "thm:rhintake-brandtramanujan-eigen-reindex"]
theorem eigen_reindex {ι S : Type*} [Fintype ι] [Fintype S] (e : ι ≃ S) (B : Matrix S S ℤ) (𝔅 : Matrix ι ι ℤ)
    (h : ∀ i j, B (e i) (e j) = 𝔅 i j) (v : ι → ℂ) (hv : v ≠ 0) (μ : ℂ)
    (hev : (𝔅.map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v) :
    (B.map (Int.cast : ℤ → ℂ)) *ᵥ (v ∘ e.symm) = μ • (v ∘ e.symm) ∧ v ∘ e.symm ≠ 0 := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_eigen_reindex.solution

end

end RHIntake.BrandtRamanujan
