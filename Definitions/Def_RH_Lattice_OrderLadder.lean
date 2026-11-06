-- GENERATED definitions from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.NonScalar, RH.Connect.OrderLadder.companion, RH.Connect.OrderLadder.qtrd, RH.Connect.OrderLadder.qnrd, RH.Connect.OrderLadder.icosian5, RH.Connect.OrderLadder.E197, RH.Connect.OrderLadder.E197_Δ, RH.Connect.OrderLadder.instIsEllipticRatE197
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Defs
import Mathlib.NumberTheory.Real.GoldenRatio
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

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- A non-scalar element: `1` and `x` are `K`-independent. -/
def NonScalar (x : A) : Prop := ∀ r : K, x ≠ r • (1 : A)

end

end RH.Connect.OrderLadder

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
variable {K : Type*} [Field K]

/-- The companion matrix of `x² − t x + 1`. -/
def companion (t : K) : Matrix (Fin 2) (Fin 2) K := !![0, -1; 1, t]

end

end RH.Connect.OrderLadder

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
variable {K : Type*} [Field K] (a b : K)

/-- The reduced trace and norm of `ℍ[K, a, b]` in coordinates. -/
def qtrd (x : ℍ[K, a, b]) : K := 2 * x.re

end

end RH.Connect.OrderLadder

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
variable {K : Type*} [Field K] (a b : K)

def qnrd (x : ℍ[K, a, b]) : K := x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2

end

end RH.Connect.OrderLadder

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion

/-- An order-5 icosian: `q = −(φ + φ⁻¹ i + j)/2 ∈ ℍ[ℝ]`, reduced trace `−φ`, norm `1`, `q⁵ = 1`. -/
noncomputable def icosian5 : ℍ[ℝ, -1, -1] :=
  ⟨-Real.goldenRatio / 2, -(Real.goldenRatio - 1) / 2, -1 / 2, 0⟩

end

end RH.Connect.OrderLadder

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
open WeierstrassCurve

def E197 : WeierstrassCurve ℚ := ⟨0, 0, 1, -5, 4⟩

end

end RH.Connect.OrderLadder

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
open WeierstrassCurve

theorem E197_Δ : E197.Δ = 197 := by
  simp only [E197, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

end

end RH.Connect.OrderLadder

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
open WeierstrassCurve

instance : E197.IsElliptic := ⟨by rw [E197_Δ]; exact isUnit_iff_ne_zero.2 (by norm_num)⟩

end

end RH.Connect.OrderLadder
