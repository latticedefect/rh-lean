-- GENERATED definitions from intake/raw/plans_2026-12-13/phase_independence/OAIStatements.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: OAIStatements) :: RH.PhaseIndependence.OAILogIndependence, RH.PhaseIndependence.OAIEPi, RH.PhaseIndependence.OAISchanuel
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/OAIStatements.lean; laid out at the pin as module Plans.Dec13.OAIStatements = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.SetTheory.Cardinal.Defs
import Mathlib.SetTheory.Cardinal.Order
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

namespace RH.PhaseIndependence
local notation "ℚ̄" => algebraicClosure ℚ ℂ
local notation "e" => Real.exp 1

section
open IntermediateField
open scoped Real Complex

/-- Rationally independent complex logarithms of algebraic numbers are algebraically independent over the algebraic numbers
in `ℂ`. On the phase route: the hypothesis of the golden-twist and holonomy doors. -/
def OAILogIndependence.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ ℚ̄) →
    LinearIndependent ℚ ℓ → AlgebraicIndependent ℚ̄ ℓ

end

end RH.PhaseIndependence

namespace RH.PhaseIndependence
local notation "ℚ̄" => algebraicClosure ℚ ℂ
local notation "e" => Real.exp 1

section
open IntermediateField
open scoped Real Complex
open Real

/-- `e` and `π` are algebraically independent over `ℚ`. On the phase route: the hypothesis of the `e + π` door. -/
def OAIEPi : Prop := AlgebraicIndependent ℚ ![e, π]

end

end RH.PhaseIndependence

namespace RH.PhaseIndependence
local notation "ℚ̄" => algebraicClosure ℚ ℂ
local notation "e" => Real.exp 1

section
open IntermediateField
open scoped Real Complex

/-- Schanuel: for `ℚ`-linearly independent `z₁, …, zₙ`, the field `ℚ(z, e^z)` has transcendence degree at least `n`.
On the phase route: the hypothesis of the `φ^e` door. -/
def OAISchanuel : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ) (h : LinearIndependent ℚ z),
    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z)))

end

end RH.PhaseIndependence
