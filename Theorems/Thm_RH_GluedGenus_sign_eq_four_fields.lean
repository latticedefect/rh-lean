-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.sign_eq_four_fields
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_sign_eq_four_fields
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Order.Notation
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.GluedGenus

section

/-- **One sign for two second fields, by a fourth.** Let `ρ'`, `ρ''`, `ρ'''` be continuous representations of
`Gal(ℚ̄/ℚ(√-D'))`, `Gal(ℚ̄/ℚ(√-D''))`, `Gal(ℚ̄/ℚ(√-D'''))` with Frobenius traces `a p`, where `D D' D'' = s² D'''`, giving
signs `c'`, `c''`, `c'''` against `ρ̃` (the conclusion of `sign_choice_two_fields` for each). If some `x` lies in
`Gal(ℚ̄/ℚ(√-D'))` and `Gal(ℚ̄/ℚ(√-D''))` but not in `Gal(ℚ̄/ℚ(√-D))`, and `ρ̃` is irreducible on
`Gal(ℚ̄/ℚ(√-D)) ∩ Gal(ℚ̄/ℚ(√-D'))` and on `Gal(ℚ̄/ℚ(√-D)) ∩ Gal(ℚ̄/ℚ(√-D''))` (where `sign_choice_two_fields` already
asks it), then `c' = c''`. Otherwise `c'''` differs from `c'` or from `c''`, `tr ρ̃` vanishes on the three-field sets of
both disagreeing pairs (`trace_eq_zero_of_sign_ne`), and with `mem_galE_of_mul` these cover `x · (H ∩ H')` or
`x · (H ∩ H'')`, against `exists_trace_ne_zero_of_span`. On the proof path it makes the sign of
`sign_choice_two_fields` the same for two second fields that meet off `Gal(ℚ̄/ℚ(√-D))`. -/
@[blueprint "thm:rh-gluedgenus-sign-eq-four-fields"]
theorem sign_eq_four_fields {n ℓ D D' D'' D''' s : ℕ} [Fact ℓ.Prime] (hn : 0 < n) (hD : 0 < D) (hD' : 0 < D')
    (hD'' : 0 < D'') (hs : D * D' * D'' = s ^ 2 * D''')
    (ρt : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (ρ' : galE D' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ' : Continuous fun h => (ρ' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (ρ'' : galE D'' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ'' : Continuous fun h => (ρ'' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (ρ''' : galE D''' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ''' : Continuous fun h => (ρ''' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) (a : ℕ → ℚ)
    (htr' : ∀ p, p.Prime → ¬ p ∣ 2 * D' * ℓ → ∀ σ : galE D', IsFrobeniusAt σ p →
      Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (htr'' : ∀ p, p.Prime → ¬ p ∣ 2 * D'' * ℓ → ∀ σ : galE D'', IsFrobeniusAt σ p →
      Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (htr''' : ∀ p, p.Prime → ¬ p ∣ 2 * D''' * ℓ → ∀ σ : galE D''', IsFrobeniusAt σ p →
      Matrix.trace (ρ''' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (c' c'' c''' : PadicAlgCl ℓ)
    (hc' : ∀ σ : galE D', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D →
      Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        c' * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hc'' : ∀ σ : galE D'', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D →
      Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        c'' * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hc''' : ∀ σ : galE D''', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D →
      Matrix.trace (ρ''' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        c''' * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (x : Field.absoluteGaloisGroup ℚ) (hx' : x ∈ galE D') (hx'' : x ∈ galE D'') (hx : x ∉ galE D)
    (hirr' : Submodule.span (PadicAlgCl ℓ) (Set.range fun κ : (galE D).subgroupOf (galE D') =>
      (ρt ((κ : galE D') : Field.absoluteGaloisGroup ℚ) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (hirr'' : Submodule.span (PadicAlgCl ℓ) (Set.range fun κ : (galE D).subgroupOf (galE D'') =>
      (ρt ((κ : galE D'') : Field.absoluteGaloisGroup ℚ) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤) :
    c' = c'' := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_sign_eq_four_fields.solution

end

end RH.GluedGenus
