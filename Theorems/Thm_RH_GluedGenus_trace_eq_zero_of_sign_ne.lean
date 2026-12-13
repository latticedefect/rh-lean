-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.trace_eq_zero_of_sign_ne
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_trace_eq_zero_of_sign_ne
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.GluedGenus

section

/-- **The three-field step.** Let `ρ'`, `ρ''` be as in `trace_eq_two_fields`, and let them give the signs `c'`, `c''`
against `ρ̃` (the conclusion of `sign_choice_two_fields`): `tr ρ' = c' · tr ρ̃` on `Gal(ℚ̄/ℚ(√-D'))` outside
`Gal(ℚ̄/ℚ(√-D))`, and `tr ρ'' = c'' · tr ρ̃` on `Gal(ℚ̄/ℚ(√-D''))` outside it. If `c' ≠ c''`, then `tr ρ̃ = 0` on
`Gal(ℚ̄/ℚ(√-D')) ∩ Gal(ℚ̄/ℚ(√-D''))` outside `Gal(ℚ̄/ℚ(√-D))`. On the proof path it is the step towards one sign for
every second field in `QuadraticDescent`. -/
@[blueprint "thm:rh-gluedgenus-trace-eq-zero-of-sign-ne"]
theorem trace_eq_zero_of_sign_ne {n ℓ D D' D'' : ℕ} [Fact ℓ.Prime] (hD' : 0 < D') (hD'' : 0 < D'')
    (ρt : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (ρ' : galE D' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ' : Continuous fun h => (ρ' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (ρ'' : galE D'' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ'' : Continuous fun h => (ρ'' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) (a : ℕ → ℚ)
    (htr' : ∀ p, p.Prime → ¬ p ∣ 2 * D' * ℓ → ∀ σ : galE D', IsFrobeniusAt σ p →
      Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (htr'' : ∀ p, p.Prime → ¬ p ∣ 2 * D'' * ℓ → ∀ σ : galE D'', IsFrobeniusAt σ p →
      Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (c' c'' : PadicAlgCl ℓ)
    (hc' : ∀ σ : galE D', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D → Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = c' * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hc'' : ∀ σ : galE D'', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D → Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = c'' * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hne : c' ≠ c'') (σ : Field.absoluteGaloisGroup ℚ) (h' : σ ∈ galE D') (h'' : σ ∈ galE D'') (hσ : σ ∉ galE D) :
    Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = 0 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_trace_eq_zero_of_sign_ne.solution

end

end RH.GluedGenus
