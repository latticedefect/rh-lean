-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: E8Holonomy) :: RH.GluedGenus.continuous_diagCyc
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean; laid out at the pin as module Plans.Dec12.E8Holonomy = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_continuous_diagCyc
import Definitions.Def_U64_E8Holonomy
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.Defs

namespace RH.GluedGenus

section

@[blueprint "thm:rh-gluedgenus-continuous-diagcyc"]
theorem continuous_diagCyc (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (k : Fin n → ℕ) :
    Continuous (fun σ => (diagCyc ℓ k σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_continuous_diagCyc.solution

end

end RH.GluedGenus
