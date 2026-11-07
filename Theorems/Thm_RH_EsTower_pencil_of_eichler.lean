-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.pencil_of_eichler
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_pencil_of_eichler
import Definitions.Def_RH_Tower_EsTower
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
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

/-- Given `BrandtFacts` and `EichlerCorrespondence`, for `ℓ ∈ primes` and `v` with `m ⬝ᵥ v = 0`: `∑ i, m i * (B ℓ *ᵥ v) i ^ 2 ≤ 4 * ℓ * ∑ i, m i * v i ^ 2`. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — pencil Hodge form from the Ramanujan bound. -/
@[blueprint "thm:rh-estower-pencil-of-eichler"]
theorem pencil_of_eichler (hF : BrandtFacts q m B primes) (hE : EichlerCorrespondence m B primes)
    (ℓ : ℕ) (hℓ : ℓ ∈ primes) (v : ι → ℝ) (hv : m ⬝ᵥ v = 0) :
    ∑ i, m i * (B ℓ *ᵥ v) i ^ 2 ≤ 4 * ℓ * ∑ i, m i * v i ^ 2 := by p2m_exact_reverting @P2MW.S_RH_EsTower_pencil_of_eichler.solution

end

end RH.EsTower
