-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: E8Holonomy) :: RH.GluedGenus.diagCyc_e8
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean; laid out at the pin as module Plans.Dec12.E8Holonomy = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_diagCyc_e8
import Definitions.Def_U64_E8Holonomy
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
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.Defs

namespace RH.GluedGenus

section

/-- At every prime `ℓ`, the representation `ε⁰ ⊕ ⋯ ⊕ ε⁶ ⊕ ε³` of `Gal(ℚ̄/ℚ)` is continuous and has Frobenius trace
`e8Neighbours p` at every prime `p ≠ ℓ`. On the gluing picture it is the holonomy of the rank-8 genus at `ℓ`. -/
@[blueprint "thm:rh-gluedgenus-diagcyc-e8"]
theorem diagCyc_e8 (ℓ : ℕ) [Fact ℓ.Prime] :
    Continuous (fun σ => (diagCyc ℓ e8Exps σ : Matrix (Fin 8) (Fin 8) (PadicAlgCl ℓ))) ∧
    ∀ p, p.Prime → p ≠ ℓ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (diagCyc ℓ e8Exps σ : Matrix (Fin 8) (Fin 8) (PadicAlgCl ℓ)) =
        algebraMap ℚ (PadicAlgCl ℓ) (e8Neighbours p : ℚ) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_diagCyc_e8.solution

end

end RH.GluedGenus
