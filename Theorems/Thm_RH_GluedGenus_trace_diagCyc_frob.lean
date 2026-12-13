-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: E8Holonomy) :: RH.GluedGenus.trace_diagCyc_frob
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean; laid out at the pin as module Plans.Dec12.E8Holonomy = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_trace_diagCyc_frob
import Definitions.Def_U64_E8Holonomy
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers

namespace RH.GluedGenus

section

@[blueprint "thm:rh-gluedgenus-trace-diagcyc-frob"]
theorem trace_diagCyc_frob (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (k : Fin n → ℕ) {σ : Field.absoluteGaloisGroup ℚ}
    {p : ℕ} (hp : p.Prime) (hpl : p ≠ ℓ) (hσ : IsFrobeniusAt σ p) :
    Matrix.trace (diagCyc ℓ k σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = ∑ i, (p : PadicAlgCl ℓ) ^ k i := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_trace_diagCyc_frob.solution

end

end RH.GluedGenus
