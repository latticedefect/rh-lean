-- GENERATED definitions from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.PSDOn, RH.Flips.PDOn, RH.Flips.NondegOn, RH.Flips.proj, RH.Flips.comp, RH.Flips.dilate, RH.Flips.σ, RH.Flips.dilFam, RH.Flips.pathGram, RH.Flips.pathPole, RH.Flips.DilationContinuous, RH.Flips.NondegAlong, RH.Flips.undilate
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_ConnectWeil
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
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
import Mathlib.Topology.Constructions
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Flips

section
open Matrix
variable {ι : Type*} [Fintype ι]

/-- `A` is positive semidefinite on `c^⊥` (the shape of the sealed `PFMat`). -/
def PSDOn (A : Matrix ι ι ℝ) (c : ι → ℝ) : Prop := ∀ w, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A *ᵥ w)

end

end RH.Flips

namespace RH.Flips

section
open Matrix
variable {ι : Type*} [Fintype ι]

/-- `A` is positive definite on `c^⊥`. -/
def PDOn (A : Matrix ι ι ℝ) (c : ι → ℝ) : Prop := ∀ w, c ⬝ᵥ w = 0 → w ≠ 0 → 0 < w ⬝ᵥ (A *ᵥ w)

end

end RH.Flips

namespace RH.Flips

section
open Matrix
variable {ι : Type*} [Fintype ι]

/-- `A` is non-degenerate on `c^⊥`: the radical of the form restricted to `c^⊥` is zero. -/
def NondegOn (A : Matrix ι ι ℝ) (c : ι → ℝ) : Prop :=
  ∀ w, c ⬝ᵥ w = 0 → (∀ u, c ⬝ᵥ u = 0 → u ⬝ᵥ (A *ᵥ w) = 0) → w = 0

end

end RH.Flips

namespace RH.Flips

section
open Matrix
variable {ι : Type*} [Fintype ι]

/-- Orthogonal projection onto `c^⊥`. -/
noncomputable def proj (c v : ι → ℝ) : ι → ℝ := v - ((c ⬝ᵥ v) / (c ⬝ᵥ c)) • c

end

end RH.Flips

namespace RH.Flips

section
open Matrix
variable {ι : Type*} [Fintype ι]

/-- The compressed form `q(v) = (Pv)·A(Pv) + (c·v)²/(c·c)`: positive definite exactly when `A` is on `c^⊥`. -/
noncomputable def comp (A : Matrix ι ι ℝ) (c v : ι → ℝ) : ℝ :=
  proj c v ⬝ᵥ (A *ᵥ proj c v) + (c ⬝ᵥ v) ^ 2 / (c ⬝ᵥ c)

end

end RH.Flips

namespace RH.Flips

section
open Matrix
open RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- Dilation `g ↦ g(·/s)`. -/
noncomputable def dilate (s : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := fun w => g (w / s)

end

end RH.Flips

namespace RH.Flips

section
open Matrix
open RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- The dilation factor taking level 2 to level `t`: `log t = σ t · log 2`. -/
noncomputable def σ (t : ℝ) : ℝ := Real.log t / Real.log 2

end

end RH.Flips

namespace RH.Flips

section
open Matrix
open RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- The dilated family at support `t`. -/
noncomputable def dilFam (ψ : ι → ℝ → ℝ) (t : ℝ) : ι → ℝ → ℝ := fun i => dilate (σ t) (ψ i)

end

end RH.Flips

namespace RH.Flips

section
open Matrix
open RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- The Gram matrix `A₀(t)` along the dilation path. -/
noncomputable def pathGram (ψ : ι → ℝ → ℝ) (t : ℝ) : Matrix ι ι ℝ := gram t (dilFam ψ t)

end

end RH.Flips

namespace RH.Flips

section
open Matrix
open RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- The photon (pole) vector `c(t)` along the dilation path. -/
noncomputable def pathPole (ψ : ι → ℝ → ℝ) (t : ℝ) : ι → ℝ := poleVec (dilFam ψ t)

end

end RH.Flips

namespace RH.Flips

section
open Matrix
open RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- **Analytic input (not proved here).** The dilated Gram matrix and photon vector are continuous in the support on
`[2, b]`. Expected true: the arch and pole terms by dominated convergence, and the prime sum is continuous across each prime
power `m` because the new term enters at the endpoint `log m` where the cross-autocorrelation vanishes
(`crossAutocorr_endpoint_zero`). It is NOT RH-strength. -/
def DilationContinuous (ψ : ι → ℝ → ℝ) (b : ℝ) : Prop :=
  ContinuousOn (pathGram ψ) (Set.Icc 2 b) ∧ ContinuousOn (pathPole ψ) (Set.Icc 2 b)

end

end RH.Flips

namespace RH.Flips

section
open Matrix
open RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- **The remaining hypothesis: non-degeneracy along the path.** The photon never vanishes and the photon-free Gram
form has zero radical at every support `t ∈ [2, b]`. -/
def NondegAlong (ψ : ι → ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 2 b, pathPole ψ t ≠ 0 ∧ NondegOn (pathGram ψ t) (pathPole ψ t)

end

end RH.Flips

namespace RH.Flips

section
open Matrix
open RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- The level-2 family whose dilation path ends at a given family `φ` at support `b`. -/
noncomputable def undilate (b : ℝ) (φ : ι → ℝ → ℝ) : ι → ℝ → ℝ := fun i => dilate (σ b)⁻¹ (φ i)

end

end RH.Flips
