-- GENERATED definitions from intake/raw/plans_2026-12-12/glued_genus/Designs.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Designs) :: RH.GluedGenus.sphereMoment, RH.GluedGenus.IsDesign, RH.GluedGenus.gegenbauer, RH.GluedGenus.IsDesignDelsarte, RH.GluedGenus.InE8Dbl, RH.GluedGenus.instDecidableInE8Dbl, RH.GluedGenus.e8RootsDbl, RH.GluedGenus.halve, RH.GluedGenus.e8Roots
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Designs.lean; laid out at the pin as module Plans.Dec12.Designs = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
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

namespace RH.GluedGenus

section
open Finset

/-- The sphere's moments: the average of `(x·u)^k` over the unit sphere of `ℝⁿ` for a unit vector `u`, namely
`(k−1)!!/(n(n+2)⋯(n+k−2))` for even `k` and `0` for odd `k`. -/
def sphereMoment (n k : ℕ) : ℚ :=
  if k % 2 = 0 then (∏ j ∈ range (k / 2), (2 * j + 1 : ℚ)) / ∏ j ∈ range (k / 2), ((n : ℚ) + 2 * j) else 0

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Finset

/-- `X` (vectors of squared norm `r2`) is a spherical `t`-design, in the moment form: for every `k ≤ t` and every `u`,
`∑_{x ∈ X} (x·u)^k = sphereMoment n k · |X| · r2^{k/2} · (u·u)^{k/2}`. On the gluing picture it measures how far each
glued object looks like the round sphere. -/
def IsDesign {n : ℕ} (t : ℕ) (r2 : ℚ) (X : Finset (Fin n → ℚ)) : Prop :=
  ∀ k ≤ t, ∀ u : Fin n → ℚ,
    ∑ x ∈ X, (x ⬝ᵥ u) ^ k = sphereMoment n k * X.card * r2 ^ (k / 2) * (u ⬝ᵥ u) ^ (k / 2)

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Finset

/-- The Gegenbauer polynomial `C_k^{(λ)}(x)`, by `(k+2) C_{k+2} = 2x(k+1+λ) C_{k+1} − (k+2λ) C_k`. -/
def gegenbauer (lam : ℚ) : ℕ → ℚ → ℚ
  | 0, _ => 1
  | 1, x => 2 * lam * x
  | k + 2, x => (2 * x * (k + 1 + lam) * gegenbauer lam (k + 1) x - (k + 2 * lam) * gegenbauer lam k x) / (k + 2)

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Finset

/-- Delsarte's test, degree by degree: `∑_{x,y ∈ X} C_k^{(n/2−1)}(⟨x,y⟩/r2) = 0` for `1 ≤ k ≤ t`. -/
def IsDesignDelsarte {n : ℕ} (t : ℕ) (r2 : ℚ) (X : Finset (Fin n → ℚ)) : Prop :=
  ∀ k, 1 ≤ k → k ≤ t → ∑ x ∈ X, ∑ y ∈ X, gegenbauer ((n : ℚ) / 2 - 1) k ((x ⬝ᵥ y) / r2) = 0

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Finset

/-- `x = 2v` for `v ∈ E8`: the coordinates of `x` are all even or all odd, and `∑ xᵢ ≡ 0 (mod 4)`. -/
def InE8Dbl (x : Fin 8 → ℤ) : Prop := (∀ i, x i % 2 = x 0 % 2) ∧ (∑ i, x i) % 4 = 0

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Finset

instance (x : Fin 8 → ℤ) : Decidable (InE8Dbl x) := by unfold InE8Dbl; infer_instance

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Finset

/-- The E8 roots in doubled coordinates (`∑ xᵢ² = 8`): 112 of shape `(±2, ±2, 0⁶)` and 128 of shape `(±1)⁸`. -/
def e8RootsDbl : Finset (Fin 8 → ℤ) :=
  ((Fintype.piFinset fun _ : Fin 8 => ({-2, 0, 2} : Finset ℤ)).filter fun x => InE8Dbl x ∧ ∑ i, x i ^ 2 = 8) ∪
  ((Fintype.piFinset fun _ : Fin 8 => ({-1, 1} : Finset ℤ)).filter fun x => InE8Dbl x ∧ ∑ i, x i ^ 2 = 8)

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Finset

/-- Halving the doubled coordinates. -/
def halve (x : Fin 8 → ℤ) : Fin 8 → ℚ := fun i => (x i : ℚ) / 2

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Finset

/-- The 240 roots of `E8`, squared norm 2. -/
def e8Roots : Finset (Fin 8 → ℚ) := e8RootsDbl.image halve

end

end RH.GluedGenus
