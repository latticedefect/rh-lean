-- GENERATED definitions from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.HodgeHyp, RH.Hodge.negForm, RH.Hodge.SeshadriSurface, RH.Hodge.SeshadriSurface.tensor, RH.Hodge.SeshadriSurface.IsAmple, RH.Hodge.SeshadriSurface.mixedEuler, RH.Hodge.SeshadriSurface.selfIntersection, RH.Hodge.SeshadriFacts, RH.Hodge.HasDuals
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Matrix.BilinearForm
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

namespace RH.Hodge

section
open Matrix
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The Hodge hypothesis for `(B, H)`: no class orthogonal to `H` has positive square. -/
def HodgeHyp (B : LinearMap.BilinForm ℝ V) (H : V) : Prop :=
  ∀ D : V, B D H = 0 → B D D ≤ 0

end

end RH.Hodge

namespace RH.Hodge

section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sign-flipped form `B(u, v) = −⟨u, A₀ v⟩`. -/
noncomputable def negForm (A₀ : Matrix n n ℝ) : LinearMap.BilinForm ℝ (n → ℝ) := -(Matrix.toBilin' A₀)

end

end RH.Hodge

namespace RH.Hodge

section
open Matrix

/-- The data of one smooth projective complex surface, as Seshadri sees it. -/
structure SeshadriSurface (LB : Type*) where
  tensor : LB → LB → LB
  pow : LB → ℕ → LB
  IsAmple : LB → Prop
  /-- `∃ s : O S.scheme ⟶ M.sheaf, s ≠ 0` -/
  HasSection : LB → Prop
  mixedEuler : LB → LB → ℤ
  selfIntersection : LB → ℤ

end

end RH.Hodge

namespace RH.Hodge

section
open Matrix
variable {LB : Type*}

/-- The Seshadri theorems used (all proved, with no sorries, in OpenAI's v4.34.1 development). -/
structure SeshadriFacts (S : SeshadriSurface LB) : Prop where
  /-- `Intersection/BivariateSurfaceEuler.lean` -/
  mixedEuler_self : ∀ L, S.mixedEuler L L = S.selfIntersection L
  /-- `Intersection/CurveIdealDegree.lean` -/
  mixedEuler_comm : ∀ L M, S.mixedEuler L M = S.mixedEuler M L
  /-- `Intersection/IntersectionBilinear.lean` -/
  mixedEuler_tensor_right_general : ∀ A, S.IsAmple A → ∀ M N P,
    S.mixedEuler M (S.tensor N P) = S.mixedEuler M N + S.mixedEuler M P
  /-- `Intersection/IntersectionBilinear.lean` -/
  mixedEuler_tensor_left_general : ∀ A, S.IsAmple A → ∀ M N P,
    S.mixedEuler (S.tensor M N) P = S.mixedEuler M P + S.mixedEuler N P
  /-- `Intersection/IntersectionBilinear.lean` -/
  mixedEuler_pow_right_general : ∀ A, S.IsAmple A → ∀ M N (n : ℕ),
    S.mixedEuler M (S.pow N n) = (n : ℤ) * S.mixedEuler M N
  /-- `Intersection/IntersectionBilinear.lean` -/
  mixedEuler_pow_left_general : ∀ A, S.IsAmple A → ∀ M N (n : ℕ),
    S.mixedEuler (S.pow M n) N = (n : ℤ) * S.mixedEuler M N
  /-- `Geometry/AmpleFromCover.lean` (`LineBundle.exists_ample_twist`) -/
  exists_ample_twist : ∀ L M, S.IsAmple L → ∃ d : ℕ, 0 < d ∧ S.IsAmple (S.tensor (S.pow L d) M)
  /-- `Intersection/PositiveSquareEffectivity.lean` (`Surface.positive_square_eventually_effective`) -/
  positive_square_eventually_effective : ∀ L, S.IsAmple L → ∀ M, 0 < S.selfIntersection M →
    0 ≤ S.mixedEuler L M → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → S.HasSection (S.pow M n)
  /-- `Intersection/EffectiveDegree.lean` (`Surface.effective_mixed_nonneg`) -/
  effective_mixed_nonneg : ∀ L, S.IsAmple L → ∀ M, S.HasSection M → 0 ≤ S.mixedEuler L M
  /-- `Intersection/SurfacePositiveSquare.lean` (`Surface.selfIntersection_pos`) -/
  selfIntersection_pos : ∀ L, S.IsAmple L → 0 < S.selfIntersection L

end

end RH.Hodge

namespace RH.Hodge

section
open Matrix
variable {LB : Type*}

/-- Not in Seshadri: every line bundle has a dual (`M ⊗ M' ≅ O`), seen numerically. -/
def HasDuals (S : SeshadriSurface LB) : Prop :=
  ∀ M, ∃ M', ∀ P, S.mixedEuler P (S.tensor M M') = 0

end

end RH.Hodge
