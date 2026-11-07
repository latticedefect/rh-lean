-- GENERATED definitions from intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean@b2b26efd (whole file; commit b2b26efd, the E8 fold on the lines Re = D/4: rh_of_foldStep, rh_of_rungDefinite, foldStep_iff_rh) :: RH.FoldOrbits.rungM, RH.FoldOrbits.RungDefinite, RH.FoldOrbits.FoldStep, RH.FoldOrbits.FoldStepPointwise, RH.FoldOrbits.spinAxis, RH.FoldOrbits.completedRung, RH.FoldOrbits.StripZero, RH.FoldOrbits.zetaOrbit, RH.FoldOrbits.rungOrbit, RH.FoldOrbits.orbitLines, RH.FoldOrbits.rungRefl, RH.FoldOrbits.grpOrbit, RH.FoldOrbits.OnAxes, RH.FoldOrbits.NoSplit, RH.FoldOrbits.OrbitDefinite, RH.FoldOrbits.badRungs, RH.FoldOrbits.OrbitFoldStep, RH.FoldOrbits.rungWeight, RH.FoldOrbits.LambdaGRH
-- (intake copy intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean; laid out at the pin as module Plans.Nov03.FoldOrbits = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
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

namespace RH.FoldOrbits

section
open Complex

/-- The rung function `M_D(w) = ζ(w) ζ(w − D/2 + 1)`. -/
noncomputable def rungM (D : ℝ) (w : ℂ) : ℂ :=
  riemannZeta w * riemannZeta (w - (D : ℂ) / 2 + 1)

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- The rung is definite: no zero of `M_D` on the midpoint line `Re w = D/4`. -/
def RungDefinite (D : ℝ) : Prop :=
  ∀ t : ℝ, rungM D ((D : ℂ) / 4 + t * I) ≠ 0

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- **The fold step.**  Definiteness propagates downward in `D`: if every rung above `D` (up to `4 + 1`)
is definite, then definiteness holds on a whole interval `(D − ε, D]` just below.  (The pointwise form
`FoldStepPointwise` is weaker and does not by itself give an induction over the reals.) -/
def FoldStep : Prop :=
  ∀ D : ℝ, 2 < D → D ≤ 4 → (∀ D' : ℝ, D < D' → D' ≤ 4 + 1 → RungDefinite D') →
    ∃ ε : ℝ, 0 < ε ∧ ∀ D'' : ℝ, 2 < D'' → D - ε < D'' → D'' ≤ D → RungDefinite D''

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- The literal pointwise form of the fold step (weaker). -/
def FoldStepPointwise : Prop :=
  ∀ D : ℝ, 2 < D → D ≤ 4 → (∀ D' : ℝ, D < D' → D' ≤ 4 + 1 → RungDefinite D') → RungDefinite D

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- Tom's spin count: `S = (D − 1)/2` spin planes (half-integers allowed). -/
noncomputable def spinAxis (D : ℝ) : ℝ := (D - 1) / 2

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- The completed (photon-free) multiplier `(2π)^{-w} Γ(w) M_D(w)`. -/
noncomputable def completedRung (D : ℝ) (w : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ (-w) * Gamma w * rungM D w

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- A zero of `ζ` in the open critical strip. -/
def StripZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- The orbit of `ρ` under the functional equation `s ↦ 1 − s` and conjugation (the zeta-side symmetry). -/
def zetaOrbit (ρ : ℂ) : Set ℂ := {ρ, 1 - ρ, (starRingEnd ℂ) ρ, 1 - (starRingEnd ℂ) ρ}

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- The zeros of the rung `M_D` generated by the `ζ`-zero `ρ`: the `ζ`-orbit on the first copy
(lines `β, 1 − β`) and its translate by `S − ½` on the second copy (lines `β + S − ½`, `S + ½ − β`). -/
def rungOrbit (D : ℝ) (ρ : ℂ) : Set ℂ :=
  zetaOrbit ρ ∪ (fun w => w + ((spinAxis D - 1 / 2 : ℝ) : ℂ)) '' zetaOrbit ρ

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- The four lines `Re = β, 1 − β, β + (S − ½), S + ½ − β` of the orbit of a zero with real part `β`. -/
def orbitLines (D β : ℝ) : Set ℝ :=
  {β, 1 - β, β + (spinAxis D - 1 / 2), spinAxis D + 1 / 2 - β}

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- The rung reflection `σ_D(w) = D/2 − w` (for the lattice theta of dimension `D`, weight `k = D/2`, this is
the cusp-form functional equation `s ↦ k − s`). -/
noncomputable def rungRefl (D : ℝ) (w : ℂ) : ℂ := (D : ℂ) / 2 - w

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- **Group form.**  The `⟨σ, c⟩`-orbit of a point `w`. -/
def grpOrbit (D : ℝ) (w : ℂ) : Set ℂ :=
  {w, (starRingEnd ℂ) w, rungRefl D w, rungRefl D ((starRingEnd ℂ) w)}

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- The orbit of `ρ` lies on the two spin axes `{½, S}`. -/
def OnAxes (D : ℝ) (ρ : ℂ) : Prop := ∀ w ∈ rungOrbit D ρ, w.re = 1 / 2 ∨ w.re = spinAxis D

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- **No orbit splits off the spin axes** (at rung `D`): every zero of `ζ` in the strip has its whole
orbit on `{½, S}`. -/
def NoSplit (D : ℝ) : Prop := ∀ ρ : ℂ, StripZero ρ → OnAxes D ρ

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- The rung `D` is **orbit-definite**: no orbit of a strip zero has a point on the midpoint line `Re = D/4`. -/
def OrbitDefinite (D : ℝ) : Prop :=
  ∀ ρ : ℂ, StripZero ρ → ∀ w ∈ rungOrbit D ρ, w.re ≠ D / 4

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- The rungs at which some orbit meets the midpoint: `D = 4β` or `D = 4(1 − β)` for `β` the real part
of a strip zero. -/
def badRungs : Set ℝ := {D | ∃ ρ : ℂ, StripZero ρ ∧ (D = 4 * ρ.re ∨ D = 4 * (1 - ρ.re))}

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- **`FoldStep`, orbitwise.**  Same statement as `FoldStep` with `RungDefinite` replaced by "no orbit
meets the midpoint". -/
def OrbitFoldStep : Prop :=
  ∀ D : ℝ, 2 < D → D ≤ 4 → (∀ D' : ℝ, D < D' → D' ≤ 4 + 1 → OrbitDefinite D') →
    ∃ ε : ℝ, 0 < ε ∧ ∀ D'' : ℝ, 2 < D'' → D - ε < D'' → D'' ≤ D → OrbitDefinite D''

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex

/-- The weight of the rung's lattice theta: `k = D/2`. -/
noncomputable def rungWeight (D : ℝ) : ℝ := D / 2

end

end RH.FoldOrbits

namespace RH.FoldOrbits

section
open Complex
open UpperHalfPlane hiding I
open ModularForm CongruenceSubgroup MatrixGroups

/-- **The generalised Riemann hypothesis for the completed `Λ(f, ·)`**, as a named proposition (open): every
zero lies on the critical line `Re s = k/2 = D/4`. -/
def LambdaGRH {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k) : Prop :=
  ∀ s : ℂ, ModularForm.Λ hk f s = 0 → s.re = (k : ℝ) / 2

end

end RH.FoldOrbits
