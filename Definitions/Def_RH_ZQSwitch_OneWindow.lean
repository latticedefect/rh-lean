-- GENERATED definitions from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.PFM, RH.ZQSwitch.OneWindow.shiftVec, RH.ZQSwitch.OneWindow.NNP, RH.ZQSwitch.OneWindow.PSD, RH.ZQSwitch.OneWindow.NonposPhoton, RH.ZQSwitch.OneWindow.PosM, RH.ZQSwitch.OneWindow.EnergyMargin, RH.ZQSwitch.OneWindow.EnergyAlong, RH.ZQSwitch.OneWindow.prime2Mat
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_DoorsMisc_Flips
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Interval.Set.Defs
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

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- Photon-free positivity of a matrix form: `G` is nonnegative on the orthogonal of the pole vector `c`. For the Weil Gram matrix this is `RH.ConnectWeil.PFMat`. -/
def PFM {κ : Type*} [Fintype κ] (G : Matrix κ κ ℝ) (c : κ → ℝ) : Prop :=
  ∀ f : κ → ℝ, c ⬝ᵥ f = 0 → 0 ≤ f ⬝ᵥ (G *ᵥ f)

end

end RH.ZQSwitch.OneWindow

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- The Galerkin-shifted coordinates: `none ↦ t`, `some i ↦ u i - t * w i`. -/
def shiftVec (u w : ι → ℝ) (t : ℝ) : Option ι → ℝ := fun o => Option.elim o t (fun i => u i - t * w i)

end

end RH.ZQSwitch.OneWindow

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- At most one negative square (real form): every plane has a nonzero vector where the form is `≥ 0`. -/
def NNP {κ : Type*} [Fintype κ] (A : Matrix κ κ ℝ) : Prop :=
  ∀ u v : κ → ℝ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ (a • u + b • v) ⬝ᵥ (A *ᵥ (a • u + b • v))

end

end RH.ZQSwitch.OneWindow

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- Positive semidefinite. -/
def PSD {κ : Type*} [Fintype κ] (A : Matrix κ κ ℝ) : Prop := ∀ u : κ → ℝ, 0 ≤ u ⬝ᵥ (A *ᵥ u)

end

end RH.ZQSwitch.OneWindow

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- The pole vector is nonzero and has a photon of energy `≤ 0`: the case in which one negative square is allowed. -/
def NonposPhoton {κ : Type*} [Fintype κ] (A : Matrix κ κ ℝ) (c : κ → ℝ) : Prop :=
  c ≠ 0 ∧ ∃ x₀, A *ᵥ x₀ = c ∧ c ⬝ᵥ x₀ ≤ 0

end

end RH.ZQSwitch.OneWindow

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- Positivity of the whole Weil form `vᵀA₀v + 2(c·v)²` on a span (`weilForm_combo_all`). -/
def PosM {κ : Type*} [Fintype κ] (A : Matrix κ κ ℝ) (c : κ → ℝ) : Prop :=
  ∀ u : κ → ℝ, 0 ≤ u ⬝ᵥ (A *ᵥ u) + 2 * (c ⬝ᵥ u) ^ 2

end

end RH.ZQSwitch.OneWindow

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- The energy margin: every photon of energy `≤ 0` of a nonzero pole vector has energy `≤ -1/2`. -/
def EnergyMargin {κ : Type*} [Fintype κ] (A : Matrix κ κ ℝ) (c : κ → ℝ) : Prop :=
  ∀ x₀, A *ᵥ x₀ = c → c ⬝ᵥ x₀ ≤ 0 → c = 0 ∨ c ⬝ᵥ x₀ ≤ -1 / 2

end

end RH.ZQSwitch.OneWindow

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- The photon-energy flip condition along the dilation path: at every support `t ∈ [2, b]` the pole vector is nonzero, the
path Gram matrix is nonsingular, and the path photon has nonzero energy. -/
def EnergyAlong (ψ : ι → ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 2 b, RH.Flips.pathPole ψ t ≠ 0 ∧ (∀ z, RH.Flips.pathGram ψ t *ᵥ z = 0 → z = 0) ∧
    ∃ x₀, RH.Flips.pathGram ψ t *ᵥ x₀ = RH.Flips.pathPole ψ t ∧ RH.Flips.pathPole ψ t ⬝ᵥ x₀ ≠ 0

end

end RH.ZQSwitch.OneWindow

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

noncomputable def prime2Mat {κ : Type*} (φ : κ → ℝ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j => RH.ConnectWeil.crossAutocorr (φ i) (φ j) (Real.log 2)

end

end RH.ZQSwitch.OneWindow
