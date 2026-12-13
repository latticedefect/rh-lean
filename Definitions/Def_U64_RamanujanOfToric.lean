-- GENERATED definitions from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.ac, RHIntake.BrandtRamanujan.normA, RHIntake.BrandtRamanujan.normC, RHIntake.BrandtRamanujan.normPoly
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

/-- `x ^ k ≡ (ac ℓ k).1 + (ac ℓ k).2 · x` modulo `x² − y x + ℓ`, coefficients in `ℤ[y]`. -/
noncomputable def ac (ℓ : ℤ) : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1, 0)
  | k + 1 => (-(C ℓ) * (ac ℓ k).2, (ac ℓ k).1 + X * (ac ℓ k).2)

end

end RHIntake.BrandtRamanujan

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

/-- The constant part of `P(x)` modulo `x² − y x + ℓ`. -/
noncomputable def normA (ℓ : ℤ) (P : ℤ[X]) : ℤ[X] := P.sum fun k a => C a * (ac ℓ k).1

end

end RHIntake.BrandtRamanujan

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

/-- The `x`-part of `P(x)` modulo `x² − y x + ℓ`. -/
noncomputable def normC (ℓ : ℤ) (P : ℤ[X]) : ℤ[X] := P.sum fun k a => C a * (ac ℓ k).2

end

end RHIntake.BrandtRamanujan

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

/-- `R(y) = A(y)² + y A(y) C(y) + ℓ C(y)²`, the norm of `P(x) = A(y) + C(y) x` from `ℤ[y][x]/(x² − y x + ℓ)` to `ℤ[y]`.
On the proof path: `R(T_ℓ)` kills every module on which `T_ℓ = σ + ℓσ⁻¹` and `P(σ) = 0`, and `R(μ) = 0` forces
`|μ| ≤ 2√ℓ` when the roots of `P` have absolute value `√ℓ`. -/
noncomputable def normPoly (ℓ : ℤ) (P : ℤ[X]) : ℤ[X] :=
  normA ℓ P ^ 2 + X * normA ℓ P * normC ℓ P + C ℓ * normC ℓ P ^ 2

end

end RHIntake.BrandtRamanujan
