-- GENERATED definitions from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.I_mem_qbar, RH.PhaseIndependence.negI, RH.PhaseIndependence.heckeAngle
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.RelClasses
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Algebraic.Integral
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

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

theorem I_mem_qbar : I ∈ ℚ̄ := by
  rw [mem_algebraicClosure_iff]
  refine (?_ : IsIntegral ℚ I).isAlgebraic
  refine ⟨X ^ 2 + 1, by monicity!, ?_⟩
  simp [eval₂_add]

end

end RH.PhaseIndependence

namespace RH.PhaseIndependence
local notation "ℚ̄" => algebraicClosure ℚ ℂ

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- `−i` as an algebraic number. -/
def negI : ℚ̄ := -⟨I, I_mem_qbar⟩

end

end RH.PhaseIndependence

namespace RH.PhaseIndependence
local notation "ℚ̄" => algebraicClosure ℚ ℂ

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- The angle of an integer Hecke value `a` at a norm `q` under the bound `a² ≤ 4q`: `θ = arccos(a/(2√q))`. -/
def heckeAngle (a : ℤ) (q : ℕ) : ℝ := Real.arccos (a / (2 * Real.sqrt q))

end

end RH.PhaseIndependence
