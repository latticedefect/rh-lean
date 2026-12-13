-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.sign_eq_of_span_three
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_sign_eq_of_span_three
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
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

/-- **The two signs agree.** In the setting of `trace_eq_zero_of_sign_ne`, if some `x` lies in `Gal(ℚ̄/ℚ(√-D'))` and
`Gal(ℚ̄/ℚ(√-D''))` but not in `Gal(ℚ̄/ℚ(√-D))`, and `ρ̃` is irreducible on the intersection of the three subgroups (its
image spans all matrices), then `c' = c''`: some `x κ` with `κ` in the intersection has nonzero trace
(`exists_trace_ne_zero_of_span`), and `x κ` lies where `trace_eq_zero_of_sign_ne` would make the trace vanish. On the
proof path it makes the sign of `sign_choice_two_fields` the same for two second fields. -/
@[blueprint "thm:rh-gluedgenus-sign-eq-of-span-three"]
theorem sign_eq_of_span_three {n ℓ D D' D'' : ℕ} [Fact ℓ.Prime] (hn : 0 < n) (hD' : 0 < D') (hD'' : 0 < D'')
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
    (x : Field.absoluteGaloisGroup ℚ) (hx' : x ∈ galE D') (hx'' : x ∈ galE D'') (hx : x ∉ galE D)
    (hirr : Submodule.span (PadicAlgCl ℓ) (Set.range fun κ : (galE D ⊓ galE D' ⊓ galE D'' : Subgroup (Field.absoluteGaloisGroup ℚ)) =>
      (ρt κ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤) :
    c' = c'' := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_sign_eq_of_span_three.solution

end

end RH.GluedGenus
