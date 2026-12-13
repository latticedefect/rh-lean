-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Invariance.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Invariance) :: RH.GluedGenus.trace_conj_invariant
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Invariance.lean; laid out at the pin as module Plans.Dec12.Invariance = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_trace_conj_invariant
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_UnitaryTransfer
import Definitions.Def_U67_Intertwiner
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
import Mathlib.Data.Fintype.Defs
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

/-- **Trace invariance.** A continuous representation `ρ` of `Gal(ℚ̄/ℚ(√-D))` whose Frobenius elements at the primes
`p ∤ 2Dℓ` have trace `a p` has `tr ρ(g₀ h g₀⁻¹) = tr ρ(h)` for every `h` and every `g₀ ∈ Gal(ℚ̄/ℚ)`. -/
@[blueprint "thm:rh-gluedgenus-trace-conj-invariant"]
theorem trace_conj_invariant {ι : Type} [Fintype ι] [DecidableEq ι] {ℓ D : ℕ} [Fact ℓ.Prime] (hD : 0 < D)
    (g0 : Field.absoluteGaloisGroup ℚ) (ρ : galE D →* Matrix.GeneralLinearGroup ι (PadicAlgCl ℓ))
    (hρ : Continuous fun h => (ρ h : Matrix ι ι (PadicAlgCl ℓ))) (a : ℕ → ℚ)
    (htr : ∀ p, p.Prime → ¬ p ∣ 2 * D * ℓ → ∀ σ : galE D, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ : Matrix ι ι (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p)) (h : galE D) :
    Matrix.trace (ρ (conjE hD g0 h) : Matrix ι ι (PadicAlgCl ℓ)) =
      Matrix.trace (ρ h : Matrix ι ι (PadicAlgCl ℓ)) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_trace_conj_invariant.solution

end

end RH.GluedGenus
