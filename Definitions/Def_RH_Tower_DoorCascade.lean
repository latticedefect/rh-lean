-- GENERATED definitions from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.qHyp, RH.DoorCascade.Wswap, RH.DoorCascade.Sgrade, RH.DoorCascade.QX, RH.DoorCascade.QuadNonneg, RH.DoorCascade.edge, RH.DoorCascade.iota, RH.DoorCascade.prim, RH.DoorCascade.IsHodgeNeg, RH.DoorCascade.CurveTowerLimit
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_CMStrip_Qlevel
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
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
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The edge form on the rank-4 Hom lattice, in the splitting `J plane x dual CM plane`:
`q(a, b) = |a|² − |b|²` (the signature-(2,2) form `(108/p) n(β) − Q*(ξ)` of `shell_lattice`). -/
def qHyp (x : E × E) : ℝ := ‖x.1‖ ^ 2 - ‖x.2‖ ^ 2

end

end RH.DoorCascade

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `W = ι = (u ↦ 1/u)` exchanges the two planes. -/
def Wswap (x : E × E) : E × E := (x.2, x.1)

end

end RH.DoorCascade

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The grading (Krein fundamental symmetry): `+1` on the J plane, `−1` on the CM plane. -/
def Sgrade (x : E × E) : E × E := (x.1, -x.2)

end

end RH.DoorCascade

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
open RH.CMStrip RH.CMStrip.StripLevel
variable {Tg : StripTarget}

/-- **`Q^(X)`**: the window form of the level restricted to the zeros with `Re s ≥ 2 − X` (the rectangle `[2 − X, b] × [−T, T]`),
`Qlevel` of the sealed development at `a = 2 − X`. -/
noncomputable def QX (L : StripLevel Tg) (X b T : ℝ) (Φ Ψ : ℂ → ℂ) : ℂ := L.Qlevel (2 - X) b T Φ Ψ

end

end RH.DoorCascade

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology

/-- Positive semidefiniteness of a symmetric matrix as non-negativity of its quadratic form. -/
def QuadNonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop := ∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ (M.mulVec v)

end

end RH.DoorCascade

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology

/-- A finite two-sided edge `g(u) = u⁻¹ Σ_{(j,m) ∈ s} c_{jm} e^{−X(ju + m/u)}`. -/
noncomputable def edge (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) (X u : ℝ) : ℝ :=
  u⁻¹ * ∑ jm ∈ s, c jm * Real.exp (-X * (jm.1 * u + jm.2 / u))

end

end RH.DoorCascade

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology

/-- `ι g (u) = u⁻² g(1/u)`: the Fricke reflection `s ↔ 2 − s` on a theta-type function. -/
noncomputable def iota (f : ℝ → ℝ) (u : ℝ) : ℝ := u⁻¹ ^ 2 * f u⁻¹

end

end RH.DoorCascade

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
open RH.Thesis RH.WeilCS
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The primitive part of a class: its projection to `H^⊥` along `H`. -/
noncomputable def prim (B : LinearMap.BilinForm ℝ V) (H D : V) : V := D - (B D H / B H H) • H

end

end RH.DoorCascade

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
open RH.Thesis RH.WeilCS
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `a` is realised as `−B(D⊥, D⊥)` by SOME Hodge datum (a symmetric form with an ample photon class). -/
def IsHodgeNeg (a : ℝ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (B : LinearMap.BilinForm ℝ V) (H D : V),
    0 < B H H ∧ HodgeHyp B H ∧ a = -(B (prim B H D) (prim B H D))

end

end RH.DoorCascade

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
open RH.Thesis RH.WeilCS
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The curve-tower statement**: every photon-free window's Weil value is a limit of Hodge negatives (one curve level per
term of the sequence; no linearity of `g ↦ D_n(g)` is asked). -/
def CurveTowerLimit : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    ∃ a : ℕ → ℝ, (∀ n, IsHodgeNeg (a n)) ∧ Tendsto a atTop (𝓝 (weilForm x g))

end

end RH.DoorCascade
