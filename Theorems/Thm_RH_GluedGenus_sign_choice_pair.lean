-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.sign_choice_pair
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_sign_choice_pair
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Even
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
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Index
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

/-- **The sign choice, one sign for two second fields.** With the inputs of `sign_choice_two_fields` for each of
`ℚ(√-D')`, `ℚ(√-D'')` and `ℚ(√-D''')`, `D D' D'' = s² D'''`, and `D D'`, `D D''` not squares, one `c` with `c² = 1` has `tr ρ' = c · tr ρ̃` on
`Gal(ℚ̄/ℚ(√-D'))` and `tr ρ'' = c · tr ρ̃` on `Gal(ℚ̄/ℚ(√-D''))`, both outside `Gal(ℚ̄/ℚ(√-D))`. On the proof path
it is the sign choice of `QuadraticDescent` for a pair of second fields: `ρ̃` (for `c = 1`) or `ρ̃ ⊗ χ_D` (for `c = -1`)
has trace `a p` at the primes inert in `ℚ(√-D)` and split in either. -/
@[blueprint "thm:rh-gluedgenus-sign-choice-pair"]
theorem sign_choice_pair {n ℓ D D' D'' D''' s : ℕ} [Fact ℓ.Prime] (hn : 0 < n) (hD : 0 < D) (hD' : 0 < D')
    (hD'' : 0 < D'') (hs : D * D' * D'' = s ^ 2 * D''')
    (ρt : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρt : Continuous fun σ => (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) (a : ℕ → ℚ)
    (htr : ∀ p, p.Prime → ¬ p ∣ 2 * D * ℓ → ∀ σ, σ ∈ galE D → IsFrobeniusAt σ p →
      Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (ρ' : galE D' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ' : Continuous fun h => (ρ' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (htr' : ∀ p, p.Prime → ¬ p ∣ 2 * D' * ℓ → ∀ σ : galE D', IsFrobeniusAt σ p →
      Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (hK' : ((galE D).subgroupOf (galE D')).index = 2)
    (hirr' : Submodule.span (PadicAlgCl ℓ) (Set.range fun κ : (galE D).subgroupOf (galE D') =>
      (ρt ((κ : galE D') : Field.absoluteGaloisGroup ℚ) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (hss' : IsTraceNondeg (ρ'.comp ((galE D).subgroupOf (galE D')).subtype))
    (ρ'' : galE D'' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ'' : Continuous fun h => (ρ'' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (htr'' : ∀ p, p.Prime → ¬ p ∣ 2 * D'' * ℓ → ∀ σ : galE D'', IsFrobeniusAt σ p →
      Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (hK'' : ((galE D).subgroupOf (galE D'')).index = 2)
    (hirr'' : Submodule.span (PadicAlgCl ℓ) (Set.range fun κ : (galE D).subgroupOf (galE D'') =>
      (ρt ((κ : galE D'') : Field.absoluteGaloisGroup ℚ) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (hss'' : IsTraceNondeg (ρ''.comp ((galE D).subgroupOf (galE D'')).subtype))
    (ρ''' : galE D''' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ''' : Continuous fun h => (ρ''' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (htr''' : ∀ p, p.Prime → ¬ p ∣ 2 * D''' * ℓ → ∀ σ : galE D''', IsFrobeniusAt σ p →
      Matrix.trace (ρ''' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (hK''' : ((galE D).subgroupOf (galE D''')).index = 2)
    (hirr''' : Submodule.span (PadicAlgCl ℓ) (Set.range fun κ : (galE D).subgroupOf (galE D''') =>
      (ρt ((κ : galE D''') : Field.absoluteGaloisGroup ℚ) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (hss''' : IsTraceNondeg (ρ'''.comp ((galE D).subgroupOf (galE D''')).subtype))
    (hsq' : ¬ IsSquare (D * D')) (hsq'' : ¬ IsSquare (D * D'')) :
    ∃ c : PadicAlgCl ℓ, c * c = 1 ∧
      (∀ σ : galE D', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D →
        Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
          c * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
      (∀ σ : galE D'', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D →
        Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
          c * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_sign_choice_pair.solution

end

end RH.GluedGenus
