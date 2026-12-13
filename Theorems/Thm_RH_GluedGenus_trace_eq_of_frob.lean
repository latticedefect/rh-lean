-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: FrobBridge) :: RH.GluedGenus.trace_eq_of_frob
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean; laid out at the pin as module Plans.Dec12.FrobBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_trace_eq_of_frob
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Finset.Defs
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.GluedGenus

section
open NumberField

/-- **Traces are determined by Frobenius traces.** Two continuous representations of `Gal(ℚ̄/ℚ)` into `GL_n(ℚ̄_ℓ)` whose
Frobenius elements have the same traces `a p` at the primes outside finite sets have the same trace at every element.
On the proof path it is the trace-agreement half of the descent hypothesis `QuadraticDescent`, and it says the traces
of the holonomy at `ℓ` are determined by the gluing eigenvalues. -/
@[blueprint "thm:rh-gluedgenus-trace-eq-of-frob"]
theorem trace_eq_of_frob {n ℓ : ℕ} [Fact ℓ.Prime] {a : ℕ → ℚ}
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)} {S₁ S₂ : Finset ℕ}
    (h₁ : Continuous fun σ => (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (h₂ : Continuous fun σ => (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (t₁ : ∀ p, p.Prime → p ∉ S₁ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (t₂ : ∀ p, p.Prime → p ∉ S₂ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (σ : Field.absoluteGaloisGroup ℚ) :
    Matrix.trace (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      Matrix.trace (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_trace_eq_of_frob.solution

end

end RH.GluedGenus
