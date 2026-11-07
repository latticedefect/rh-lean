-- GENERATED definitions from intake/raw/plans_2026-11-03/horn_v2/HornWick.lean@348a7cff (whole file; commit 348a7cff, the jitterbug / photon-shedding / Brandt-level route: rh_of_shedIsWeil, rh_of_door (kept whole; Part A, a copy of ArchSplit, stays as unnoded helpers)) :: RH.Plans.HornWick.Arch.archKernel, RH.Plans.HornWick.Arch.ellipticKernel, RH.Plans.HornWick.Arch.archKernelOdd, RH.Plans.HornWick.Wick.contKernel, RH.Plans.HornWick.Wick.flipKernel, RH.Plans.HornWick.Wick.sectorKernel, RH.Plans.HornWick.Ladder.chebA, RH.Plans.HornWick.Ladder.NonScalar, RH.Plans.HornWick.Cusp.ladderS, RH.Plans.HornWick.Shed.Level.noConfusion, RH.Plans.HornWick.Shed.Level.casesOn, RH.Plans.HornWick.Shed.Level, RH.Plans.HornWick.Shed.Level.mk.noConfusion, RH.Plans.HornWick.Shed.Level.mk, RH.Plans.HornWick.Shed.Level.rec, RH.Plans.HornWick.Shed.Level.ι, RH.Plans.HornWick.Shed.Level.fin, RH.Plans.HornWick.Shed.Level.ℓ, RH.Plans.HornWick.Shed.Level.m, RH.Plans.HornWick.Shed.Level.B, RH.Plans.HornWick.Shed.Level.fr, RH.Plans.HornWick.Shed.Level.μ, RH.Plans.HornWick.Shed.Level.PhotonShedLadder, RH.Plans.HornWick.Shed.Level.lapQuad, RH.Plans.HornWick.Shed.Level.hodgeQ, RH.Plans.HornWick.LadderStatement, RH.Plans.HornWick.CuspStatement, RH.Plans.HornWick.ShedIsWeil, RH.Plans.HornWick.Door.noConfusion, RH.Plans.HornWick.Door, RH.Plans.HornWick.Door.rec, RH.Plans.HornWick.Door.casesOn, RH.Plans.HornWick.Door.mk, RH.Plans.HornWick.Door.mk.noConfusion, RH.Plans.HornWick.Door.κ, RH.Plans.HornWick.Door.levels
-- (intake copy intake/raw/plans_2026-11-03/horn_v2/HornWick.lean; laid out at the pin as module Plans.Nov03.HornWick = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice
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

namespace RH.HornWick.Arch

section
open scoped Real
open Complex

/-- `k(τ) = Re ψ(¼ + iτ/2) − log π`, the same definition as the sealed `RH.Thesis.archKernel`. -/
noncomputable def archKernel (τ : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + (τ : ℂ) / 2 * Complex.I)).re - Real.log Real.pi

end

end RH.HornWick.Arch

namespace RH.HornWick.Arch

section
open scoped Real
open Complex

/-- The order-2 elliptic kernel of the (2,3,n) ladder, the `n = 2` case of
`EllipticLimit.ellipticKernel` (same definition, copied). -/
noncomputable def ellipticKernel (n : ℕ) (r : ℝ) : ℝ :=
  (∑ k ∈ Finset.Ioo 0 n, Real.cosh ((Real.pi - 2 * Real.pi * k / n) * r)
      / (2 * n * Real.sin (Real.pi * k / n))) / Real.cosh (Real.pi * r)

end

end RH.HornWick.Arch

namespace RH.HornWick.Arch

section
open scoped Real
open Complex

/-- The odd (Γ_ℝ(s+1), i.e. L(χ,s)-type) arch kernel `Re ψ(¾ + iτ/2) − log π`. -/
noncomputable def archKernelOdd (τ : ℝ) : ℝ :=
  (Complex.digamma (3 / 4 + (τ : ℂ) / 2 * Complex.I)).re - Real.log Real.pi

end

end RH.HornWick.Arch

namespace RH.HornWick.Wick

section
open scoped Real
open MeasureTheory Set Arch

/-- The cusp-limit (`Γ_ℂ`-type) kernel `Re ψ(½ + iτ) − log 2π`: the `n → ∞` limit of the order-`n` corners. -/
noncomputable def contKernel (τ : ℝ) : ℝ := (Complex.digamma (1 / 2 + (τ : ℂ) * Complex.I)).re - Real.log (2 * π)

end

end RH.HornWick.Wick

namespace RH.HornWick.Wick

section
open scoped Real
open MeasureTheory Set Arch

/-- The flip kernel `(π/2) sech(πτ) = 2π · ellipticKernel 2 τ`: the order-2 elliptic term at `i`. -/
noncomputable def flipKernel (τ : ℝ) : ℝ := (π / 2) / Real.cosh (π * τ)

end

end RH.HornWick.Wick

namespace RH.HornWick.Wick

section
open scoped Real
open MeasureTheory Set Arch

/-- The sector kernel: `ε = +1` the even sector (`ζ`), `ε = −1` the odd sector (`L(χ₋₃)`). -/
noncomputable def sectorKernel (ε : ℝ) (τ : ℝ) : ℝ := contKernel τ - ε * flipKernel τ

end

end RH.HornWick.Wick

namespace RH.HornWick.Ladder

section
open scoped Real
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- `a_0 = 0, a_1 = 1, a_{n+2} = t a_{n+1} − d a_n`. -/
def chebA (t d : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | (n + 2) => t * chebA t d (n + 1) - d * chebA t d n

end

end RH.HornWick.Ladder

namespace RH.HornWick.Ladder

section
open scoped Real
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- `x` is not a scalar. -/
def NonScalar (x : A) : Prop := ∀ r : K, x ≠ r • (1 : A)

end

end RH.HornWick.Ladder

namespace RH.HornWick.Cusp

section
open scoped Real
open Filter Topology

/-- The normalised trace square of a rung of projective order `n`: `s = 4 cos²(π/n)`. -/
noncomputable def ladderS (n : ℕ) : ℝ := 4 * Real.cos (π / n) ^ 2

end

end RH.HornWick.Cusp

namespace RH.HornWick.Shed

section
open scoped Real
open Matrix

structure Level where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  ℓ : ℕ
  ℓ_ge : 2 ≤ ℓ
  m : ι → ℝ
  B : Matrix ι ι ℝ
  m_pos : ∀ i, 0 < m i
  B_nonneg : ∀ i j, 0 ≤ B i j
  row_sum : ∀ i, ∑ j, B i j = (ℓ : ℝ) + 1
  selfAdj : ∀ i j, m i * B i j = m j * B j i
  fr : ι → ι
  fr_invol : Function.Involutive fr
  m_fr : ∀ i, m (fr i) = m i
  B_fr : ∀ i j, B (fr i) (fr j) = B i j

attribute [instance] Level.fin Level.dec

end

end RH.HornWick.Shed

namespace RH.HornWick.Shed.Level

section
open scoped Real
open Matrix
variable (L : Level)

/-- The photon eigenvalue `ℓ + 1`. -/
def μ : ℝ := (L.ℓ : ℝ) + 1

end

end RH.HornWick.Shed.Level

namespace RH.HornWick.Shed.Level

section
open scoped Real
open Matrix
variable (L : Level)

/-- **Ramanujan = the photon-shed ladder**: every photon-free eigenvector has `s = λ²/ℓ ≤ 4` (`λ² ≤ 4ℓ`).  For the 58 levels at
`ℓ = 2` this is `FillM8.ramanujan_sq` (`λ² ≤ 8`, `ram<q>` certificates; `tower_levels`), a kernel-checked certificate. -/
def PhotonShedLadder : Prop :=
  ∀ (v : L.ι → ℝ) (lam : ℝ), v ≠ 0 → L.m ⬝ᵥ v = 0 → L.B *ᵥ v = lam • v → lam ^ 2 ≤ 4 * (L.ℓ : ℝ)

end

end RH.HornWick.Shed.Level

namespace RH.HornWick.Shed.Level

section
open scoped Real
open Matrix
variable (L : Level)

/-- The Laplacian quadratic form `D · Lap D`, `Lap = (μ − B) diag(1/m)`. -/
noncomputable def lapQuad (D : L.ι → ℝ) : ℝ :=
  ∑ i, (L.μ * D i ^ 2 / L.m i - ∑ j, L.B i j * D i * D j / L.m j)

end

end RH.HornWick.Shed.Level

namespace RH.HornWick.Shed.Level

section
open scoped Real
open Matrix
variable (L : Level)

/-- **The level's Hodge form** `(Σ D)² − D·Lap D` (`FillM8.hodgeLap`, `x ⬝ (J − Lap) x`). -/
noncomputable def hodgeQ (D : L.ι → ℝ) : ℝ := (∑ i, D i) ^ 2 - L.lapQuad D

end

end RH.HornWick.Shed.Level

namespace RH.HornWick

section
open scoped Real

def LadderStatement : Prop :=
  (∀ {t d : ℝ}, 0 < d → t ^ 2 < 4 * d → ∀ {n : ℕ}, 1 ≤ n → Ladder.chebA t d n = 0 →
      ∃ k : ℤ, 0 < k ∧ k < n ∧ t ^ 2 / d = 4 * Real.cos ((k : ℝ) * π / n) ^ 2) ∧
  (∀ {d : ℝ}, 0 < d → ∀ {n : ℕ}, 1 ≤ n → ∀ {k : ℤ}, 0 < k → k < n →
      Ladder.chebA (2 * Real.sqrt d * Real.cos ((k : ℝ) * π / n)) d n = 0) ∧
  (∀ {t d : ℝ}, 0 < d → 2 * Real.sqrt d ≤ t → ∀ n : ℕ, Ladder.chebA t d (n + 1) ≠ 0)

end

end RH.HornWick

namespace RH.HornWick

section
open scoped Real

open Filter Topology in
def CuspStatement : Prop :=
  Tendsto Cusp.ladderS atTop (𝓝 4) ∧
  (∀ {t d : ℝ}, 0 < d → (t ^ 2 / d = 4 ↔ |t| = 2 * Real.sqrt d)) ∧
  (∀ {ℓ : ℝ}, 0 < ℓ → ℓ ≠ 1 → 4 < (ℓ + 1) ^ 2 / ℓ) ∧
  Cusp.ladderS 2 = 0 ∧
  (∀ τ : ℝ, Arch.archKernel τ = Wick.contKernel τ - 2 * π * Arch.ellipticKernel 2 τ)

end

end RH.HornWick

namespace RH.HornWick

section
open scoped Real

/-- **THE OPEN STEP.**  For every window `g` at level `x > 1` with zero pole moment (photon removed from the window), there is a level
`k` of the family and a photon-shed vector `D` (`Σ D = 0`) whose Hodge form is `−W_x(g)`: `W_x(g) = −Q_k(D)`.  Tom: *"the Ricci flow
that sheds the photon leaves the Weil form."*  Missing (exactly): the map `g ↦ D` (`U` of `CascadeBridge`) for the genuine Brandt
levels — see the preamble of Part 4 and NOTES §4. -/
def ShedIsWeil {κ : Type} (L : κ → Shed.Level) : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 →
    ∃ k : κ, ∃ D : (L k).ι → ℝ, ∑ j, D j = 0 ∧ RH.Thesis.weilForm x g = -(L k).hodgeQ D

end

end RH.HornWick

namespace RH.HornWick

section
open scoped Real

/-- **The door.**  Fields 1–2 are proofs (`ladderStatement_holds`, `cuspStatement_holds`); Field 3 is the shed ladder on each level;
Field 4 is the open step. -/
structure Door where
  κ : Type
  levels : κ → Shed.Level
  jitterbug : LadderStatement
  cuspWick : CuspStatement
  shed : ∀ k, (levels k).PhotonShedLadder
  openStep : ShedIsWeil levels

end

end RH.HornWick
