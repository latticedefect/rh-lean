-- GENERATED definitions from intake/raw/plans_2026-11-01/bridge_port/VisibleZeros.lean@fadf030c (whole file; commit fadf030c, a level with no negative plane has no visible off-line zero) :: RH.Bridge.BrandtTower.NegPlaneG, RH.Bridge.VisibleZeros.LevelZeroSum, RH.Bridge.VisibleZeros.LevelZeroSum.Q
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/VisibleZeros.lean; laid out at the pin as module Plans.Nov01.BridgeVisibleZeros = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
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

namespace RH.Bridge.BrandtTower

section

/-- A negative-definite plane for `f` spanned by `u, v` in an arbitrary `ℂ`-module. -/
def NegPlaneG {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V → V → ℂ) (u v : V) : Prop :=
  LinearIndependent ℂ ![u, v] ∧ ∀ a b : ℂ, (a, b) ≠ 0 → (f (a • u + b • v) (a • u + b • v)).re < 0

end

end RH.Bridge.BrandtTower

namespace RH.Bridge.VisibleZeros

section
open Complex RH.Bridge.BrandtTower

/-- **`LevelZeroSum`: the explicit-formula shape of one symmetric level on a span `V`** (the output of L3; named
here, proved nowhere yet).

The window form `Q` of the level is the sum over the *visible* zeros `s` (`Ξ s = 0`, `|Im s| < H`) of
`conj (ev (1 - s̄) u) * ev s v`, minus the pole square, plus the contribution `tail` of the zeros above the
visible height. Here `ev s φ = φ̂((s - ½)/i)`. The pairing partner of `s` is `1 - s̄`: the Weil term of a zero
is `conj(û(γ̄)) · v̂(γ)` and `s = ½ + iγ` gives `γ̄ ↔ 1 - s̄`. For an on-line zero `1 - s̄ = s` and the term is
the square `|ev s u|²`-sesquilinear piece `conj (ev s u) * ev s v` (`reflect_of_re_half`). For an off-line zero the
partner `1 - s̄ ≠ s` is a different visible zero (`Ξ (1 - s̄) = 0` by `zero_quadruple`), and the two terms
`conj (ev s' u) ev s v + conj (ev s u) ev s' v` form the indefinite rank-2 piece. (The `explicit` of the first
draft, `∑ conj (ev s u) * ev s v`, is positive for every zero and cannot produce this piece.)

Fields beyond the first draft (each is needed for the theorem, see `visible_on_line_of_noNegPlane`):
* `vis_complete`: every zero of `Ξ` below the height is listed (the zeros are taken simple: the list is a `Finset`
  and `resolves` makes the functionals independent; multiple zeros are L3's business).
* `tail_le` replaces `tail_psd : ∀ v, 0 ≤ (tail v v).re`. **`tail_psd` makes the theorem FALSE**: on `V = ℂ³`
  with the coordinate functionals `(pole, ev s, ev s') = (x₀, x₁, x₂)` and an off-line pair `s, s'`, take
  `tail = 10 (|x₀|² + |x₁|² + |x₂|²)` (positive semidefinite). Then
  `Q = 9 |x₀|² + 10 |x₁|² + 10 |x₂|² + (conj x₁ x₂ + conj x₂ x₁)` is positive definite, so there is no negative
  plane, yet there is an off-line visible zero: a large PSD tail cancels the pole ghost and the pair's negative
  square. The honest version is a relative norm bound: the tail is at most `ε < 1` times the energy of the
  resolved functionals (`tail_le`), which is what the Sylvester plane needs and which should hold with
  `ε → 0` when the tail is the small contribution of the zeros above `H`. -/
structure LevelZeroSum (Ξ : ℂ → ℂ) (H : ℝ) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- The window form of the level on `V`. -/
  Q : V → V → ℂ
  /-- The visible zeros. -/
  vis : Finset ℂ
  vis_zero : ∀ s ∈ vis, Ξ s = 0 ∧ |s.im| < H
  /-- Every zero below the visible height is listed. -/
  vis_complete : ∀ s, |s.im| < H → Ξ s = 0 → s ∈ vis
  /-- `φ ↦ φ̂((s - ½)/i)`. -/
  ev : ℂ → V →ₗ[ℂ] ℂ
  pole : V →ₗ[ℂ] ℂ
  tail : V → V → ℂ
  /-- The tail is dominated by `ε < 1` times the energy of the resolved functionals (crude norm bound). -/
  ε : ℝ
  ε_lt : ε < 1
  tail_le : ∀ v, (tail v v).re ≤ ε * (∑ s ∈ vis, Complex.normSq (ev s v) + Complex.normSq (pole v))
  /-- The visible-zero functionals and the pole are linearly independent on `V`. -/
  resolves : LinearIndependent ℂ
    (Sum.elim (fun s : {x // x ∈ vis} => ev s.1) (fun _ : Unit => pole))
  explicit : ∀ u v, Q u v =
    (∑ s ∈ vis, (starRingEnd ℂ) (ev (1 - (starRingEnd ℂ) s) u) * ev s v)
      - (starRingEnd ℂ) (pole u) * pole v + tail u v

end

end RH.Bridge.VisibleZeros
