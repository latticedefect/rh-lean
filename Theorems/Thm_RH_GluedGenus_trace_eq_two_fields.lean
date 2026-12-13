-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.trace_eq_two_fields
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_trace_eq_two_fields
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

/-- **Two second fields agree in trace on their common part.** Continuous representations `ρ'` of `Gal(ℚ̄/ℚ(√-D'))` and
`ρ''` of `Gal(ℚ̄/ℚ(√-D''))` whose Frobenius elements have trace `a p` (at `p ∤ 2D'ℓ`, resp. `p ∤ 2D''ℓ`) have equal
traces on `Gal(ℚ̄/ℚ(√-D')) ∩ Gal(ℚ̄/ℚ(√-D''))`, by Chebotarev on that open subgroup. On the proof path it compares the
signs that two second fields give in `sign_choice_two_fields`. -/
@[blueprint "thm:rh-gluedgenus-trace-eq-two-fields"]
theorem trace_eq_two_fields {n ℓ D' D'' : ℕ} [Fact ℓ.Prime] (hD' : 0 < D') (hD'' : 0 < D'')
    (ρ' : galE D' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ' : Continuous fun h => (ρ' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (ρ'' : galE D'' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ'' : Continuous fun h => (ρ'' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) (a : ℕ → ℚ)
    (htr' : ∀ p, p.Prime → ¬ p ∣ 2 * D' * ℓ → ∀ σ : galE D', IsFrobeniusAt σ p →
      Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (htr'' : ∀ p, p.Prime → ¬ p ∣ 2 * D'' * ℓ → ∀ σ : galE D'', IsFrobeniusAt σ p →
      Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (σ : Field.absoluteGaloisGroup ℚ) (h' : σ ∈ galE D') (h'' : σ ∈ galE D'') :
    Matrix.trace (ρ' ⟨σ, h'⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = Matrix.trace (ρ'' ⟨σ, h''⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_trace_eq_two_fields.solution

end

end RH.GluedGenus
