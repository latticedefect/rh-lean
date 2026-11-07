-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.lap_gap_of_eichler
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_lap_gap_of_eichler
import Definitions.Def_RH_Tower_EsTower
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {q : ℕ} {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}

/-- Given `BrandtFacts` and `EichlerCorrespondence`, for `ℓ ∈ primes` and `x` with `∑ i, x i = 0`: `(ℓ + 1 - 2 * √ℓ) * ∑ i, x i ^ 2 / m i ≤ x ⬝ᵥ (lap m (ℓ + 1) (B ℓ) *ᵥ x)`. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — weighted graph Laplacian (mu − B)diag(1/m) is positive semidefinite (Perron-Frobenius) and has a spectral gap. -/
@[blueprint "thm:rh-estower-lap-gap-of-eichler"]
theorem lap_gap_of_eichler (hF : BrandtFacts q m B primes) (hE : EichlerCorrespondence m B primes)
    (ℓ : ℕ) (hℓ : ℓ ∈ primes) (x : ι → ℝ) (hx : ∑ i, x i = 0) :
    ((ℓ : ℝ) + 1 - 2 * Real.sqrt ℓ) * ∑ i, x i ^ 2 / m i ≤ x ⬝ᵥ (lap m ((ℓ : ℝ) + 1) (B ℓ) *ᵥ x) := by p2m_exact_reverting @P2MW.S_RH_EsTower_lap_gap_of_eichler.solution

end

end RH.EsTower
