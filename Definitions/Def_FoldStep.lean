-- GENERATED definitions from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.ZeroFreeAbove, RH.FoldStepChase.FoldStepAt, RH.FoldStepChase.RungDefiniteUpTo, RH.FoldStepChase.zeroBox, RH.FoldStepChase.badUpTo
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.ZetaZeros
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

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- `ζ` has no zero on the half-plane `Re s > θ`. -/
def ZeroFreeAbove (θ : ℝ) : Prop := ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

end

end RH.FoldStepChase

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- The fold step at the one rung `D`: if every rung in `(D, 5]` is definite, some interval `(D − ε, D]` of rungs above `2` is
definite. -/
def FoldStepAt (D : ℝ) : Prop :=
  (∀ D' : ℝ, D < D' → D' ≤ 4 + 1 → RungDefinite D') →
    ∃ ε : ℝ, 0 < ε ∧ ∀ D'' : ℝ, 2 < D'' → D - ε < D'' → D'' ≤ D → RungDefinite D''

end

end RH.FoldStepChase

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- Rung `D` is definite up to height `T`: no zero of `M_D` on its corner line `Re w = D/4` with `|Im w| ≤ T`. -/
def RungDefiniteUpTo (D T : ℝ) : Prop := ∀ t : ℝ, |t| ≤ T → rungM D ((D : ℂ) / 4 + t * I) ≠ 0

end

end RH.FoldStepChase

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- The zeros of `ζ` in the box `0 ≤ Re ≤ 1`, `|Im| ≤ T`. -/
def zeroBox (T : ℝ) : Set ℂ := (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-T) T) ∩ riemannZetaZeros

end

end RH.FoldStepChase

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- The rungs a box zero `ρ` can reach: `4 Re ρ` and `4(1 − Re ρ)`. -/
def badUpTo (T : ℝ) : Set ℝ :=
  (fun ρ : ℂ => 4 * ρ.re) '' zeroBox T ∪ (fun ρ : ℂ => 4 * (1 - ρ.re)) '' zeroBox T

end

end RH.FoldStepChase
